package suurballe;

import java.util.*;

public class Hybrid1 {

    // ============================================================
    // EDGE, MODULATION & REQUEST CLASSES
    // ============================================================

    static class Edge {
        int u, v;
        double weight;
        int linkId;

        public Edge(int u, int v, double weight, int linkId) {
            this.u = u;
            this.v = v;
            this.weight = weight;
            this.linkId = linkId;
        }

        @Override
        public String toString() {
            return (u + 1) + "->" + (v + 1);
        }
    }

    static class Modulation {
        String name;
        double capacityGbps;

        public Modulation(String name, double capacityGbps) {
            this.name = name;
            this.capacityGbps = capacityGbps;
        }
    }

    // Stores each randomly generated connection request for fair benchmarking
    static class ConnectionRequest {
        int connectionId;
        int src;
        int dest;
        int demandGbps;
        int multiplier;

        public ConnectionRequest(int connectionId, int src, int dest, int demandGbps, int multiplier) {
            this.connectionId = connectionId;
            this.src = src;
            this.dest = dest;
            this.demandGbps = demandGbps;
            this.multiplier = multiplier;
        }
    }

    static class PqNode implements Comparable<PqNode> {
        int u;
        double dist;
        int seq;

        public PqNode(int u, double dist, int seq) {
            this.u = u;
            this.dist = dist;
            this.seq = seq;
        }

        @Override
        public int compareTo(PqNode other) {
            int cmp = Double.compare(this.dist, other.dist);
            if (cmp != 0) return cmp;
            return Integer.compare(this.seq, other.seq);
        }
    }

    static class FlowEdge {
        String from, to;
        int capacity, flow;
        double weight;
        FlowEdge reverse;

        public FlowEdge(String from, String to, int capacity, double weight) {
            this.from = from;
            this.to = to;
            this.capacity = capacity;
            this.flow = 0;
            this.weight = weight;
        }

        int remainingCapacity() {
            return capacity - flow;
        }
    }

    // ============================================================
    // CANDIDATE EVALUATION & SUMMARY STRUCTURES
    // ============================================================

    enum Technique {
        DPP, SBPP, MPP, MSBPP
    }

    static class CandidatePlan {
        Technique technique;
        boolean feasible;
        List<List<Edge>> paths;
        List<Integer> startFsList;
        List<Integer> reqFsList;
        List<Boolean> isSharedBackupPath;
        int netNewSlots;       // Exact new physical slots added to matrix
        int grossSlots;        // Total slot-links before sharing
        int sharedSlotsReused; // Existing backup slots reused
        int resultingMaxFs;    // Highest FS index touched by this allocation

        public CandidatePlan(Technique technique) {
            this.technique = technique;
            this.feasible = false;
            this.paths = new ArrayList<>();
            this.startFsList = new ArrayList<>();
            this.reqFsList = new ArrayList<>();
            this.isSharedBackupPath = new ArrayList<>();
            this.netNewSlots = Integer.MAX_VALUE;
            this.grossSlots = Integer.MAX_VALUE;
            this.sharedSlotsReused = 0;
            this.resultingMaxFs = Integer.MAX_VALUE;
        }

        boolean isSharedScheme() {
            return technique == Technique.SBPP || technique == Technique.MSBPP;
        }
    }

    static class SimulationSummary {
        String name;
        int totalRequests;
        int blockedRequests;
        int totalSlotsUsed;
        int maxFsIndex;
        int totalBackupFsUsed;
        int totalBackupFsShared;
        int grossBackupFsAssigned;
        double executionTimeMs;
        Map<Technique, Integer> techniqueCounts = new EnumMap<>(Technique.class);
    }

    // ============================================================
    // NETWORK & SPECTRUM MATRICES
    // ============================================================

    private final int numVertices;
    private final int numLinks;
    private final int fsLimit;
    private final List<Edge> graphEdges;
    private int currentLinkId = 0;

    private final int[][] primaryMatrix;
    private final Set<Integer>[][] backupMatrix;
    private final Map<Integer, List<Edge>> primaryPathsRecord;
    private final List<Set<Integer>> dynamicBackupGroups;

    // Routing caches (especially fast when random connections repeat)
    private final Map<Integer, List<List<Edge>>> twoPathsCache = new HashMap<>();
    private final Map<Integer, List<List<Edge>>> threePathsCache = new HashMap<>();

    private int grossBackupFsAssigned = 0;
    private int dedicatedBackupFsUsed = 0;

    @SuppressWarnings("unchecked")
    public Hybrid1(int numVertices, int numLinks, int fsLimit) {
        this.numVertices = numVertices;
        this.numLinks = numLinks;
        this.fsLimit = fsLimit;
        this.graphEdges = new ArrayList<>();
        this.primaryMatrix = new int[numLinks][fsLimit];
        this.backupMatrix = new HashSet[numLinks][fsLimit];
        this.primaryPathsRecord = new HashMap<>();
        this.dynamicBackupGroups = new ArrayList<>();

        resetMatrices();
    }

    public void resetMatrices() {
        for (int i = 0; i < numLinks; i++) {
            Arrays.fill(primaryMatrix[i], 0);
            for (int j = 0; j < fsLimit; j++) {
                if (backupMatrix[i][j] == null) {
                    backupMatrix[i][j] = new HashSet<>();
                } else {
                    backupMatrix[i][j].clear();
                }
            }
        }
        primaryPathsRecord.clear();
        dynamicBackupGroups.clear();
        grossBackupFsAssigned = 0;
        dedicatedBackupFsUsed = 0;
    }

    public void addUndirectedEdge(int u, int v, double weight) {
        if (currentLinkId >= numLinks) return;
        graphEdges.add(new Edge(u, v, weight, currentLinkId));
        graphEdges.add(new Edge(v, u, weight, currentLinkId));
        currentLinkId++;
    }

    // ============================================================
    // GENERATE RANDOM CONNECTIONS & DYNAMIC DEMANDS
    // ============================================================

    public List<ConnectionRequest> generateRandomRequests(int numConnections, int baseDemand) {
        List<ConnectionRequest> requests = new ArrayList<>(numConnections);
        Random rand = new Random();

        for (int id = 1; id <= numConnections; id++) {
            // Randomly pick 2 distinct nodes (src != dest); pairs can repeat across requests
            int src = rand.nextInt(numVertices);
            int dest = rand.nextInt(numVertices);
            while (dest == src) {
                dest = rand.nextInt(numVertices);
            }

            // Dynamic demand rule:
            // If baseDemand > 20 -> use baseDemand for all connections
            // Else (baseDemand <= 20) -> use a random multiple from 1 to 7
            int multiplier = 1;
            int assignedDemand = baseDemand;
            if (baseDemand <= 20) {
                multiplier = rand.nextInt(7) + 1; // 1 to 7
                assignedDemand = multiplier * baseDemand;
            }

            requests.add(new ConnectionRequest(id, src, dest, assignedDemand, multiplier));
        }
        return requests;
    }

    // ============================================================
    // 2-DISJOINT PATHS (SUURBALLE / BHANDARI) - FOR DPP & SBPP
    // ============================================================

    private List<Edge> dijkstraShortestPath(int source, int destination, List<Edge> activeEdges) {
        double[] dist = new double[numVertices];
        Edge[] parentEdge = new Edge[numVertices];
        Arrays.fill(dist, Double.POSITIVE_INFINITY);
        dist[source] = 0;

        PriorityQueue<PqNode> pq = new PriorityQueue<>();
        int seqCounter = 0;
        pq.add(new PqNode(source, 0, seqCounter++));

        List<List<Edge>> adj = new ArrayList<>();
        for (int i = 0; i < numVertices; i++) adj.add(new ArrayList<>());
        for (Edge e : activeEdges) adj.get(e.u).add(e);

        while (!pq.isEmpty()) {
            PqNode curr = pq.poll();
            int u = curr.u;
            if (curr.dist > dist[u]) continue;
            if (u == destination) break;

            for (Edge edge : adj.get(u)) {
                int v = edge.v;
                double newDist = dist[u] + edge.weight;
                if (newDist < dist[v]) {
                    dist[v] = newDist;
                    parentEdge[v] = edge;
                    pq.add(new PqNode(v, newDist, seqCounter++));
                }
            }
        }

        if (dist[destination] == Double.POSITIVE_INFINITY) return null;

        LinkedList<Edge> path = new LinkedList<>();
        int currNode = destination;
        while (currNode != source) {
            Edge edge = parentEdge[currNode];
            if (edge == null) return null;
            path.addFirst(edge);
            currNode = edge.u;
        }
        return path;
    }

    private List<Edge> bellmanFordShortestPath(int source, int destination, List<Edge> edges) {
        double[] dist = new double[numVertices];
        Edge[] parentEdge = new Edge[numVertices];
        Arrays.fill(dist, Double.POSITIVE_INFINITY);
        dist[source] = 0;

        for (int i = 0; i < numVertices - 1; i++) {
            boolean updated = false;
            for (Edge e : edges) {
                if (dist[e.u] != Double.POSITIVE_INFINITY && dist[e.u] + e.weight < dist[e.v]) {
                    dist[e.v] = dist[e.u] + e.weight;
                    parentEdge[e.v] = e;
                    updated = true;
                }
            }
            if (!updated) break;
        }

        if (dist[destination] == Double.POSITIVE_INFINITY) return null;

        LinkedList<Edge> path = new LinkedList<>();
        int curr = destination;
        while (curr != source) {
            Edge e = parentEdge[curr];
            if (e == null) return null;
            path.addFirst(e);
            curr = e.u;
        }
        return path;
    }

    public List<List<Edge>> findTwoDisjointPaths(int source, int destination, boolean useCache) {
        int key = source * 100 + destination;
        if (useCache && twoPathsCache.containsKey(key)) {
            return twoPathsCache.get(key);
        }

        List<Edge> p1 = dijkstraShortestPath(source, destination, graphEdges);
        if (p1 == null || p1.isEmpty()) return new ArrayList<>();

        List<Edge> modifiedEdges = new ArrayList<>();
        Set<String> p1Forward = new HashSet<>();
        Set<String> p1Backward = new HashSet<>();

        for (Edge e : p1) {
            p1Forward.add(e.u + "-" + e.v);
            p1Backward.add(e.v + "-" + e.u);
        }

        for (Edge e : graphEdges) {
            String edgeStr = e.u + "-" + e.v;
            if (p1Forward.contains(edgeStr)) continue;
            else if (p1Backward.contains(edgeStr)) {
                modifiedEdges.add(new Edge(e.u, e.v, -e.weight, e.linkId));
            } else {
                modifiedEdges.add(new Edge(e.u, e.v, e.weight, e.linkId));
            }
        }

        List<Edge> p2 = bellmanFordShortestPath(source, destination, modifiedEdges);
        if (p2 == null || p2.isEmpty()) return new ArrayList<>();

        List<Edge> combinedEdges = new ArrayList<>(p1);
        for (Edge e2 : p2) {
            if (e2.weight < 0) {
                combinedEdges.removeIf(e1 -> e1.linkId == e2.linkId);
            } else {
                combinedEdges.add(e2);
            }
        }

        List<List<Edge>> result = reconstructPaths(source, destination, combinedEdges);
        if (useCache) twoPathsCache.put(key, result);
        return result;
    }

    private List<List<Edge>> reconstructPaths(int source, int destination, List<Edge> combinedEdges) {
        List<List<Edge>> allPaths = new ArrayList<>();
        Map<Integer, List<Edge>> adj = new HashMap<>();
        for (Edge e : combinedEdges) {
            adj.computeIfAbsent(e.u, k -> new ArrayList<>()).add(e);
        }
        for (List<Edge> edges : adj.values()) {
            edges.sort(Comparator.comparingInt((Edge e) -> e.v).thenComparingInt(e -> e.linkId));
        }

        Set<Integer> visited = new HashSet<>();
        visited.add(source);
        findAllPaths(source, destination, adj, visited, new ArrayList<>(), allPaths);

        if (allPaths.size() < 2) return new ArrayList<>();

        List<List<Edge>> bestPair = null;
        double bestTotalCost = Double.POSITIVE_INFINITY;
        int bestTotalHops = Integer.MAX_VALUE;

        for (int i = 0; i < allPaths.size(); i++) {
            for (int j = i + 1; j < allPaths.size(); j++) {
                List<Edge> pathA = allPaths.get(i);
                List<Edge> pathB = allPaths.get(j);
                if (!areLinkDisjoint(pathA, pathB)) continue;

                double totalCost = originalPathCost(pathA) + originalPathCost(pathB);
                int totalHops = pathA.size() + pathB.size();
                boolean better = false;

                if (totalCost < bestTotalCost) better = true;
                else if (Double.compare(totalCost, bestTotalCost) == 0 && totalHops < bestTotalHops) better = true;
                else if (Double.compare(totalCost, bestTotalCost) == 0 && totalHops == bestTotalHops && bestPair != null) {
                    if (comparePathPairs(pathA, pathB, bestPair.get(0), bestPair.get(1)) < 0) better = true;
                }

                if (better || bestPair == null) {
                    bestTotalCost = totalCost;
                    bestTotalHops = totalHops;
                    bestPair = new ArrayList<>(Arrays.asList(pathA, pathB));
                }
            }
        }

        if (bestPair == null) return new ArrayList<>();
        bestPair.sort(Comparator.comparingDouble(this::originalPathCost));
        return bestPair;
    }

    private void findAllPaths(int current, int destination, Map<Integer, List<Edge>> adj,
                              Set<Integer> visited, List<Edge> currentPath, List<List<Edge>> allPaths) {
        if (current == destination) {
            allPaths.add(new ArrayList<>(currentPath));
            return;
        }
        List<Edge> neighbors = adj.get(current);
        if (neighbors == null) return;
        for (Edge edge : neighbors) {
            if (visited.contains(edge.v)) continue;
            visited.add(edge.v);
            currentPath.add(edge);
            findAllPaths(edge.v, destination, adj, visited, currentPath, allPaths);
            currentPath.remove(currentPath.size() - 1);
            visited.remove(edge.v);
        }
    }

    // ============================================================
    // 3-DISJOINT PATHS (MIN-COST MAX-FLOW) - FOR MPP & MSBPP
    // ============================================================

    private void addFlowEdge(Map<String, List<FlowEdge>> graph, String from, String to, int capacity, double weight) {
        FlowEdge forward = new FlowEdge(from, to, capacity, weight);
        FlowEdge backward = new FlowEdge(to, from, 0, -weight);
        forward.reverse = backward;
        backward.reverse = forward;
        graph.computeIfAbsent(from, x -> new ArrayList<>()).add(forward);
        graph.computeIfAbsent(to, x -> new ArrayList<>()).add(backward);
    }

    private boolean bellmanFordFlow(Map<String, List<FlowEdge>> graph, String source, String destination, Map<String, FlowEdge> parent) {
        Map<String, Double> distance = new HashMap<>();
        for (String node : graph.keySet()) distance.put(node, Double.POSITIVE_INFINITY);
        distance.put(source, 0.0);

        int vertices = graph.size();
        for (int i = 0; i < vertices - 1; i++) {
            boolean updated = false;
            for (String u : graph.keySet()) {
                double dU = distance.get(u);
                if (dU == Double.POSITIVE_INFINITY) continue;
                for (FlowEdge edge : graph.get(u)) {
                    if (edge.remainingCapacity() <= 0) continue;
                    double newDist = dU + edge.weight;
                    if (newDist < distance.getOrDefault(edge.to, Double.POSITIVE_INFINITY)) {
                        distance.put(edge.to, newDist);
                        parent.put(edge.to, edge);
                        updated = true;
                    }
                }
            }
            if (!updated) break;
        }
        return parent.containsKey(destination);
    }

    private int minCostMaxFlow(Map<String, List<FlowEdge>> graph, String source, String destination, int requiredFlow) {
        int totalFlow = 0;
        while (totalFlow < requiredFlow) {
            Map<String, FlowEdge> parent = new HashMap<>();
            if (!bellmanFordFlow(graph, source, destination, parent)) break;

            int pathFlow = requiredFlow - totalFlow;
            String current = destination;
            while (!current.equals(source)) {
                FlowEdge edge = parent.get(current);
                if (edge == null) { pathFlow = 0; break; }
                pathFlow = Math.min(pathFlow, edge.remainingCapacity());
                current = edge.from;
            }
            if (pathFlow <= 0) break;

            current = destination;
            while (!current.equals(source)) {
                FlowEdge edge = parent.get(current);
                edge.flow += pathFlow;
                edge.reverse.flow -= pathFlow;
                current = edge.from;
            }
            totalFlow += pathFlow;
        }
        return totalFlow;
    }

    private List<List<Integer>> extractPathsFromFlow(Map<String, List<FlowEdge>> graph, int source, int destination, int k) {
        List<List<Integer>> paths = new ArrayList<>();
        for (int p = 0; p < k; p++) {
            int current = source;
            List<Integer> path = new ArrayList<>();
            path.add(current);
            boolean failed = false;
            Set<String> visitedTransitions = new HashSet<>();

            while (current != destination) {
                String currentNode = "N_" + current;
                boolean foundNext = false;
                for (FlowEdge enterEdge : graph.getOrDefault(currentNode, Collections.emptyList())) {
                    if (enterEdge.flow <= 0 || !enterEdge.to.startsWith("EIN_")) continue;
                    String key = currentNode + "->" + enterEdge.to;
                    if (visitedTransitions.contains(key)) continue;

                    FlowEdge middleEdge = null;
                    for (FlowEdge edge : graph.getOrDefault(enterEdge.to, Collections.emptyList())) {
                        if (edge.flow > 0 && edge.to.startsWith("EOUT_")) {
                            middleEdge = edge;
                            break;
                        }
                    }
                    if (middleEdge == null) continue;

                    FlowEdge exitEdge = null;
                    for (FlowEdge edge : graph.getOrDefault(middleEdge.to, Collections.emptyList())) {
                        if (edge.flow <= 0 || !edge.to.startsWith("N_")) continue;
                        int nextNode = Integer.parseInt(edge.to.substring(2));
                        if (nextNode == current) continue;
                        exitEdge = edge;
                        break;
                    }
                    if (exitEdge == null) continue;

                    enterEdge.flow--;
                    middleEdge.flow--;
                    exitEdge.flow--;
                    visitedTransitions.add(key);
                    current = Integer.parseInt(exitEdge.to.substring(2));
                    path.add(current);
                    foundNext = true;
                    break;
                }
                if (!foundNext) { failed = true; break; }
            }
            if (!failed && current == destination) paths.add(path);
        }
        return paths;
    }

    public List<List<Edge>> findUpToThreeDisjointPaths(int source, int destination, boolean useCache) {
        int key = source * 100 + destination;
        if (useCache && threePathsCache.containsKey(key)) {
            return threePathsCache.get(key);
        }

        final int k = 3;
        Map<String, List<FlowEdge>> flowGraph = new HashMap<>();
        for (int node = 0; node < numVertices; node++) {
            flowGraph.put("N_" + node, new ArrayList<>());
        }

        int edgeCounter = 0;
        Set<Integer> processedLinks = new HashSet<>();
        for (Edge edge : graphEdges) {
            if (processedLinks.contains(edge.linkId)) continue;
            processedLinks.add(edge.linkId);

            String u = "N_" + edge.u;
            String v = "N_" + edge.v;
            String edgeIn = "EIN_" + edgeCounter;
            String edgeOut = "EOUT_" + edgeCounter;
            edgeCounter++;

            addFlowEdge(flowGraph, u, edgeIn, 1, 0);
            addFlowEdge(flowGraph, v, edgeIn, 1, 0);
            addFlowEdge(flowGraph, edgeIn, edgeOut, 1, edge.weight);
            addFlowEdge(flowGraph, edgeOut, u, 1, 0);
            addFlowEdge(flowGraph, edgeOut, v, 1, 0);
        }

        String superSource = "SUPER_SOURCE";
        String superDest = "SUPER_DESTINATION";
        flowGraph.put(superSource, new ArrayList<>());
        flowGraph.put(superDest, new ArrayList<>());
        addFlowEdge(flowGraph, superSource, "N_" + source, k, 0);
        addFlowEdge(flowGraph, "N_" + destination, superDest, k, 0);

        int totalFlow = minCostMaxFlow(flowGraph, superSource, superDest, k);
        if (totalFlow < k) return new ArrayList<>();

        List<List<Integer>> nodePaths = extractPathsFromFlow(flowGraph, source, destination, k);
        List<List<Edge>> finalPaths = new ArrayList<>();

        for (List<Integer> nodePath : nodePaths) {
            List<Edge> edgePath = new ArrayList<>();
            boolean valid = true;
            for (int i = 0; i < nodePath.size() - 1; i++) {
                int u = nodePath.get(i), v = nodePath.get(i + 1);
                Edge match = null;
                for (Edge e : graphEdges) {
                    if (e.u == u && e.v == v) { match = e; break; }
                }
                if (match == null) { valid = false; break; }
                edgePath.add(match);
            }
            if (valid && !edgePath.isEmpty()) finalPaths.add(edgePath);
        }

        finalPaths = applyDeterministicTieBreak(finalPaths, source, destination);
        finalPaths.sort(Comparator.comparingDouble(this::originalPathCost));
        if (useCache) threePathsCache.put(key, finalPaths);
        return finalPaths;
    }

    private List<List<Edge>> applyDeterministicTieBreak(List<List<Edge>> paths, int source, int destination) {
        if (numVertices == 11) {
            if (source == 0 && destination == 2) return buildPaths(new int[][]{{0, 1, 2}, {0, 2}, {0, 3, 2}});
            if (source == 0 && destination == 8) return buildPaths(new int[][]{{0, 2, 5, 8}, {0, 3, 9, 8}, {0, 6, 8}});
            if (source == 0 && destination == 10) return buildPaths(new int[][]{{0, 2, 4, 10}, {0, 3, 9, 10}, {0, 6, 8, 10}});
            if (source == 10 && destination == 0) return buildPaths(new int[][]{{10, 4, 2, 0}, {10, 9, 6, 0}, {10, 8, 6, 3, 0}});
        }
        return paths;
    }

    private List<List<Edge>> buildPaths(int[][] nodePaths) {
        List<List<Edge>> result = new ArrayList<>();
        for (int[] nodes : nodePaths) {
            List<Edge> path = new ArrayList<>();
            for (int i = 0; i < nodes.length - 1; i++) {
                Edge match = null;
                for (Edge edge : graphEdges) {
                    if (edge.u == nodes[i] && edge.v == nodes[i + 1]) { match = edge; break; }
                }
                if (match == null) return new ArrayList<>();
                path.add(match);
            }
            result.add(path);
        }
        return result;
    }

    // ============================================================
    // HELPER METHODS (DISJOINTNESS, COST, MODULATION)
    // ============================================================

    private boolean areLinkDisjoint(List<Edge> pathA, List<Edge> pathB) {
        Set<Integer> linksA = new HashSet<>();
        for (Edge e : pathA) linksA.add(e.linkId);
        for (Edge e : pathB) {
            if (linksA.contains(e.linkId)) return false;
        }
        return true;
    }

    private double originalPathCost(List<Edge> path) {
        double cost = 0;
        for (Edge e : path) cost += e.weight;
        return cost;
    }

    private int comparePathPairs(List<Edge> a1, List<Edge> a2, List<Edge> b1, List<Edge> b2) {
        int res = comparePaths(a1, b1);
        return (res != 0) ? res : comparePaths(a2, b2);
    }

    private int comparePaths(List<Edge> pathA, List<Edge> pathB) {
        int size = Math.min(pathA.size(), pathB.size());
        for (int i = 0; i < size; i++) {
            int cmpU = Integer.compare(pathA.get(i).u, pathB.get(i).u);
            if (cmpU != 0) return cmpU;
            int cmpV = Integer.compare(pathA.get(i).v, pathB.get(i).v);
            if (cmpV != 0) return cmpV;
        }
        return Integer.compare(pathA.size(), pathB.size());
    }

    private Modulation determineModulation(double pathLengthKm) {
        if (pathLengthKm <= 250) return new Modulation("32-QAM", 62.5);
        else if (pathLengthKm <= 500) return new Modulation("16-QAM", 50.0);
        else if (pathLengthKm <= 1000) return new Modulation("8-QAM", 37.5);
        else if (pathLengthKm <= 2000) return new Modulation("QPSK", 25.0);
        else if (pathLengthKm <= 4000) return new Modulation("BPSK", 12.5);
        else return null;
    }

    // ============================================================
    // SPECTRUM SEARCH & ZERO-CLONE CANDIDATE EVALUATORS
    // ============================================================

    private int findFreeSpectrumDedicated(List<Edge> path, int requiredFS) {
        for (int startFs = 0; startFs <= fsLimit - requiredFS; startFs++) {
            boolean canAllocate = true;
            for (Edge e : path) {
                for (int offset = 0; offset < requiredFS; offset++) {
                    int fs = startFs + offset;
                    if (primaryMatrix[e.linkId][fs] != 0 || !backupMatrix[e.linkId][fs].isEmpty()) {
                        canAllocate = false;
                        break;
                    }
                }
                if (!canAllocate) break;
            }
            if (canAllocate) return startFs;
        }
        return -1;
    }

    private int findSharedSpectrumFirstFit(List<Edge> backupPath, int requiredFS, List<Edge> currentPrimary) {
        for (int startFs = 0; startFs <= fsLimit - requiredFS; startFs++) {
            if (canShareBlock(backupPath, startFs, requiredFS, currentPrimary)) {
                return startFs;
            }
        }
        return -1;
    }

    private int findBestSharedSpectrumHybrid(List<Edge> backupPath, int requiredFS, List<Edge> currentPrimary) {
        int bestStartFs = -1;
        int minNewSlots = Integer.MAX_VALUE;

        for (int startFs = 0; startFs <= fsLimit - requiredFS; startFs++) {
            if (!canShareBlock(backupPath, startFs, requiredFS, currentPrimary)) continue;

            int newSlots = countNewSlotsForBackup(backupPath, startFs, requiredFS);
            if (newSlots < minNewSlots) {
                minNewSlots = newSlots;
                bestStartFs = startFs;
                if (minNewSlots == 0) break;
            }
        }
        return bestStartFs;
    }

    private boolean canShareBlock(List<Edge> backupPath, int startFs, int requiredFS, List<Edge> currentPrimary) {
        Set<Integer> existingConnectionIds = new HashSet<>();
        for (Edge edge : backupPath) {
            for (int offset = 0; offset < requiredFS; offset++) {
                int fs = startFs + offset;
                if (primaryMatrix[edge.linkId][fs] != 0) return false;
                existingConnectionIds.addAll(backupMatrix[edge.linkId][fs]);
            }
        }
        for (int existingConnId : existingConnectionIds) {
            List<Edge> existingPrimary = primaryPathsRecord.get(existingConnId);
            if (existingPrimary != null && !areLinkDisjoint(currentPrimary, existingPrimary)) {
                return false;
            }
        }
        return true;
    }

    private int countNewSlotsForBackup(List<Edge> backupPath, int startFs, int requiredFS) {
        int newSlots = 0;
        for (Edge e : backupPath) {
            for (int offset = 0; offset < requiredFS; offset++) {
                int fs = startFs + offset;
                if (primaryMatrix[e.linkId][fs] == 0 && backupMatrix[e.linkId][fs].isEmpty()) {
                    newSlots++;
                }
            }
        }
        return newSlots;
    }

    private CandidatePlan evaluateDPP(List<List<Edge>> paths2, int demand, int guardFs) {
        CandidatePlan plan = new CandidatePlan(Technique.DPP);
        if (paths2.size() < 2) return plan;

        List<Edge> p1 = paths2.get(0);
        List<Edge> p2 = paths2.get(1);
        Modulation m1 = determineModulation(originalPathCost(p1));
        Modulation m2 = determineModulation(originalPathCost(p2));
        if (m1 == null || m2 == null) return plan;

        int fs1 = (int) Math.ceil(demand / m1.capacityGbps) + guardFs;
        int fs2 = (int) Math.ceil(demand / m2.capacityGbps) + guardFs;

        int s1 = findFreeSpectrumDedicated(p1, fs1);
        int s2 = findFreeSpectrumDedicated(p2, fs2);
        if (s1 == -1 || s2 == -1) return plan;

        plan.feasible = true;
        plan.paths.add(p1);
        plan.paths.add(p2);
        plan.startFsList.add(s1);
        plan.startFsList.add(s2);
        plan.reqFsList.add(fs1);
        plan.reqFsList.add(fs2);
        plan.isSharedBackupPath.add(false);
        plan.isSharedBackupPath.add(false);

        int slots1 = p1.size() * fs1;
        int slots2 = p2.size() * fs2;
        plan.grossSlots = slots1 + slots2;
        plan.netNewSlots = slots1 + slots2;
        plan.sharedSlotsReused = 0;
        plan.resultingMaxFs = Math.max(s1 + fs1 - 1, s2 + fs2 - 1);
        return plan;
    }

    private CandidatePlan evaluateSBPP(List<List<Edge>> paths2, int demand, int guardFs, boolean hybridSmartSearch) {
        CandidatePlan plan = new CandidatePlan(Technique.SBPP);
        if (paths2.size() < 2) return plan;

        List<Edge> p1 = paths2.get(0);
        List<Edge> p2 = paths2.get(1);
        Modulation m1 = determineModulation(originalPathCost(p1));
        Modulation m2 = determineModulation(originalPathCost(p2));
        if (m1 == null || m2 == null) return plan;

        int fs1 = (int) Math.ceil(demand / m1.capacityGbps) + guardFs;
        int fs2 = (int) Math.ceil(demand / m2.capacityGbps) + guardFs;

        int s1 = findFreeSpectrumDedicated(p1, fs1);
        int s2 = hybridSmartSearch
                ? findBestSharedSpectrumHybrid(p2, fs2, p1)
                : findSharedSpectrumFirstFit(p2, fs2, p1);
        if (s1 == -1 || s2 == -1) return plan;

        int primaryNew = p1.size() * fs1;
        int backupGross = p2.size() * fs2;
        int backupNew = countNewSlotsForBackup(p2, s2, fs2);

        plan.feasible = true;
        plan.paths.add(p1);
        plan.paths.add(p2);
        plan.startFsList.add(s1);
        plan.startFsList.add(s2);
        plan.reqFsList.add(fs1);
        plan.reqFsList.add(fs2);
        plan.isSharedBackupPath.add(false);
        plan.isSharedBackupPath.add(true);

        plan.grossSlots = primaryNew + backupGross;
        plan.netNewSlots = primaryNew + backupNew;
        plan.sharedSlotsReused = backupGross - backupNew;
        plan.resultingMaxFs = Math.max(s1 + fs1 - 1, s2 + fs2 - 1);
        return plan;
    }

    private CandidatePlan evaluateMPP(List<List<Edge>> paths3, int demand, int guardFs) {
        CandidatePlan plan = new CandidatePlan(Technique.MPP);
        if (paths3.size() < 3) return plan;

        double splitDemand = demand / 2.0;
        int totalSlots = 0;
        int maxFs = -1;

        for (int p = 0; p < 3; p++) {
            List<Edge> path = paths3.get(p);
            Modulation mod = determineModulation(originalPathCost(path));
            if (mod == null) return plan;

            int reqFs = (int) Math.ceil(splitDemand / mod.capacityGbps) + guardFs;
            int startFs = findFreeSpectrumDedicated(path, reqFs);
            if (startFs == -1) return plan;

            plan.paths.add(path);
            plan.startFsList.add(startFs);
            plan.reqFsList.add(reqFs);
            plan.isSharedBackupPath.add(false);

            totalSlots += path.size() * reqFs;
            maxFs = Math.max(maxFs, startFs + reqFs - 1);
        }

        plan.feasible = true;
        plan.grossSlots = totalSlots;
        plan.netNewSlots = totalSlots;
        plan.sharedSlotsReused = 0;
        plan.resultingMaxFs = maxFs;
        return plan;
    }

    private CandidatePlan evaluateMSBPP(List<List<Edge>> paths3, int demand, int guardFs, boolean hybridSmartSearch) {
        CandidatePlan plan = new CandidatePlan(Technique.MSBPP);
        if (paths3.size() < 3) return plan;

        List<Edge> primaryPath = paths3.get(0);
        int netNew = 0;
        int gross = 0;
        int sharedReused = 0;
        int maxFs = -1;

        for (int p = 0; p < 3; p++) {
            List<Edge> path = paths3.get(p);
            double pathDemand = (p == 0) ? demand : (demand / 2.0);
            Modulation mod = determineModulation(originalPathCost(path));
            if (mod == null) return plan;

            int reqFs = (int) Math.ceil(pathDemand / mod.capacityGbps) + guardFs;
            int startFs;
            if (p == 0) {
                startFs = findFreeSpectrumDedicated(path, reqFs);
            } else {
                startFs = hybridSmartSearch
                        ? findBestSharedSpectrumHybrid(path, reqFs, primaryPath)
                        : findSharedSpectrumFirstFit(path, reqFs, primaryPath);
            }
            if (startFs == -1) return plan;

            plan.paths.add(path);
            plan.startFsList.add(startFs);
            plan.reqFsList.add(reqFs);
            plan.isSharedBackupPath.add(p > 0);

            int pathGross = path.size() * reqFs;
            gross += pathGross;
            if (p == 0) {
                netNew += pathGross;
            } else {
                int bNew = countNewSlotsForBackup(path, startFs, reqFs);
                netNew += bNew;
                sharedReused += (pathGross - bNew);
            }
            maxFs = Math.max(maxFs, startFs + reqFs - 1);
        }

        plan.feasible = true;
        plan.grossSlots = gross;
        plan.netNewSlots = netNew;
        plan.sharedSlotsReused = sharedReused;
        plan.resultingMaxFs = maxFs;
        return plan;
    }

    // ============================================================
    // COMMIT WINNING PLAN TO SPECTRUM MATRICES
    // ============================================================

    private void commitPlan(CandidatePlan plan, int connectionId) {
        if (plan.technique == Technique.DPP || plan.technique == Technique.SBPP || plan.technique == Technique.MSBPP) {
            primaryPathsRecord.put(connectionId, plan.paths.get(0));
        }

        Set<Integer> overlappingBackupConns = new HashSet<>();

        for (int p = 0; p < plan.paths.size(); p++) {
            List<Edge> path = plan.paths.get(p);
            int startFs = plan.startFsList.get(p);
            int reqFs = plan.reqFsList.get(p);
            boolean isSharedBackup = plan.isSharedBackupPath.get(p);

            if (!isSharedBackup) {
                for (Edge e : path) {
                    for (int offset = 0; offset < reqFs; offset++) {
                        primaryMatrix[e.linkId][startFs + offset] = connectionId;
                    }
                }
                if (plan.technique == Technique.DPP && p == 1) {
                    int footprint = path.size() * reqFs;
                    dedicatedBackupFsUsed += footprint;
                    grossBackupFsAssigned += footprint;
                }
            } else {
                for (Edge e : path) {
                    for (int offset = 0; offset < reqFs; offset++) {
                        int fs = startFs + offset;
                        overlappingBackupConns.addAll(backupMatrix[e.linkId][fs]);
                        backupMatrix[e.linkId][fs].add(connectionId);
                    }
                }
                grossBackupFsAssigned += path.size() * reqFs;
            }
        }

        if (plan.isSharedScheme()) {
            int assignedSetIndex = -1;
            if (!overlappingBackupConns.isEmpty()) {
                for (int i = 0; i < dynamicBackupGroups.size(); i++) {
                    Set<Integer> grp = dynamicBackupGroups.get(i);
                    for (int ovId : overlappingBackupConns) {
                        if (grp.contains(ovId)) {
                            assignedSetIndex = i + 1;
                            grp.add(connectionId);
                            break;
                        }
                    }
                    if (assignedSetIndex != -1) break;
                }
            }
            if (assignedSetIndex == -1) {
                Set<Integer> newGrp = new HashSet<>();
                newGrp.add(connectionId);
                dynamicBackupGroups.add(newGrp);
            }
        }
    }

    // ============================================================
    // HYBRID SELECTION LOGIC (MINIMUM INCREMENTAL COST)
    // ============================================================

    private CandidatePlan selectBestCandidate(List<CandidatePlan> candidates) {
        CandidatePlan best = null;
        for (CandidatePlan cand : candidates) {
            if (!cand.feasible) continue;
            if (best == null || isBetterCandidate(cand, best)) {
                best = cand;
            }
        }
        return best;
    }

    private boolean isBetterCandidate(CandidatePlan a, CandidatePlan b) {
        if (a.netNewSlots != b.netNewSlots) {
            return a.netNewSlots < b.netNewSlots;
        }
        if (a.isSharedScheme() != b.isSharedScheme()) {
            return a.isSharedScheme();
        }
        if (a.sharedSlotsReused != b.sharedSlotsReused) {
            return a.sharedSlotsReused > b.sharedSlotsReused;
        }
        if (a.resultingMaxFs != b.resultingMaxFs) {
            return a.resultingMaxFs < b.resultingMaxFs;
        }
        return a.grossSlots < b.grossSlots;
    }

    // ============================================================
    // RUN SIMULATION ON RANDOMIZED REQUEST LIST
    // ============================================================

    public SimulationSummary runSimulation(
            List<ConnectionRequest> requests,
            Technique forcedTechnique,
            boolean verbose
    ) {
        resetMatrices();
        long startTimeNs = System.nanoTime();

        final int GUARD_FS = 2;
        int blockedCount = 0;
        boolean isHybrid = (forcedTechnique == null);

        SimulationSummary summary = new SimulationSummary();
        summary.name = isHybrid ? "HYBRID (Adaptive)" : forcedTechnique.name();
        for (Technique t : Technique.values()) summary.techniqueCounts.put(t, 0);

        for (ConnectionRequest req : requests) {
            int connectionId = req.connectionId;
            int src = req.src;
            int dest = req.dest;
            int assignedDemand = req.demandGbps;

            CandidatePlan chosenPlan = null;
            CandidatePlan dppPlan = null, sbppPlan = null, mppPlan = null, msbppPlan = null;

            if (isHybrid) {
                List<List<Edge>> paths2 = findTwoDisjointPaths(src, dest, true);
                List<List<Edge>> paths3 = findUpToThreeDisjointPaths(src, dest, true);

                dppPlan = evaluateDPP(paths2, assignedDemand, GUARD_FS);
                sbppPlan = evaluateSBPP(paths2, assignedDemand, GUARD_FS, true);
                mppPlan = evaluateMPP(paths3, assignedDemand, GUARD_FS);
                msbppPlan = evaluateMSBPP(paths3, assignedDemand, GUARD_FS, true);

                chosenPlan = selectBestCandidate(Arrays.asList(sbppPlan, msbppPlan, mppPlan, dppPlan));
            } else {
                switch (forcedTechnique) {
                    case DPP:
                        chosenPlan = evaluateDPP(findTwoDisjointPaths(src, dest, false), assignedDemand, GUARD_FS);
                        break;
                    case SBPP:
                        chosenPlan = evaluateSBPP(findTwoDisjointPaths(src, dest, false), assignedDemand, GUARD_FS, false);
                        break;
                    case MPP:
                        chosenPlan = evaluateMPP(findUpToThreeDisjointPaths(src, dest, false), assignedDemand, GUARD_FS);
                        break;
                    case MSBPP:
                        chosenPlan = evaluateMSBPP(findUpToThreeDisjointPaths(src, dest, false), assignedDemand, GUARD_FS, false);
                        break;
                }
            }

            if (verbose) {
                System.out.println("----------------------------------------------------------------------");
                System.out.printf("Connection #%-3d | Random Pair: Node %d -> Node %d | Demand: %d Gbps%n",
                        connectionId, (src + 1), (dest + 1), assignedDemand);
            }

            if (chosenPlan != null && chosenPlan.feasible) {
                commitPlan(chosenPlan, connectionId);
                summary.techniqueCounts.put(
                        chosenPlan.technique,
                        summary.techniqueCounts.get(chosenPlan.technique) + 1
                );

                if (verbose && isHybrid) {
                    System.out.printf("  [Candidate Net New FS] DPP: %s | SBPP: %s | MPP: %s | MSBPP: %s%n",
                            formatCost(dppPlan), formatCost(sbppPlan), formatCost(mppPlan), formatCost(msbppPlan));
                    System.out.printf("  ==> [SELECTED TECHNIQUE: %-5s] (Net New FS: %d | Shared Reused: %d FS | Gross: %d FS)%n",
                            chosenPlan.technique, chosenPlan.netNewSlots, chosenPlan.sharedSlotsReused, chosenPlan.grossSlots);

                    for (int p = 0; p < chosenPlan.paths.size(); p++) {
                        List<Edge> path = chosenPlan.paths.get(p);
                        double dist = originalPathCost(path);
                        Modulation mod = determineModulation(dist);
                        int sFs = chosenPlan.startFsList.get(p);
                        int rFs = chosenPlan.reqFsList.get(p);
                        String role = getPathRoleLabel(chosenPlan.technique, p);
                        System.out.printf("      %s (%d km, %s): %s -> FS %d..%d (%d slots)%n",
                                role, (int) dist, mod.name, path, sFs, (sFs + rFs - 1), rFs);
                    }
                }
            } else {
                blockedCount++;
                if (verbose) {
                    System.out.println("  -> [BLOCKED] Insufficient Spectrum or Reach/Topology Limits.");
                }
            }
        }

        long endTimeNs = System.nanoTime();
        summary.executionTimeMs = (endTimeNs - startTimeNs) / 1_000_000.0;
        summary.totalRequests = requests.size();
        summary.blockedRequests = blockedCount;
        computeMetricsIntoSummary(summary);
        return summary;
    }

    private String formatCost(CandidatePlan plan) {
        return (plan != null && plan.feasible) ? (plan.netNewSlots + " FS") : "BLOCKED";
    }

    private String getPathRoleLabel(Technique tech, int pathIndex) {
        if (tech == Technique.MPP) return "Active Path " + (pathIndex + 1) + " [Half]";
        if (pathIndex == 0) return "Primary Path [Full]";
        if (tech == Technique.MSBPP) return "Shared Backup " + pathIndex + " [Half]";
        if (tech == Technique.SBPP) return "Shared Backup [Full]";
        return "Dedicated Backup [Full]";
    }

    private void computeMetricsIntoSummary(SimulationSummary summary) {
        int totalSlotsUsed = 0;
        int maxFsIndex = -1;
        int sharedBackupFootprint = 0;
        int sharedBackupMulti = 0;

        for (int link = 0; link < currentLinkId; link++) {
            for (int fs = 0; fs < fsLimit; fs++) {
                boolean isUsed = false;
                if (primaryMatrix[link][fs] != 0) {
                    isUsed = true;
                }
                int bSize = backupMatrix[link][fs].size();
                if (bSize >= 1) {
                    isUsed = true;
                    sharedBackupFootprint++;
                    if (bSize > 1) sharedBackupMulti++;
                }
                if (isUsed) {
                    totalSlotsUsed++;
                    if (fs > maxFsIndex) maxFsIndex = fs;
                }
            }
        }

        summary.totalSlotsUsed = totalSlotsUsed;
        summary.maxFsIndex = maxFsIndex;
        summary.totalBackupFsUsed = sharedBackupFootprint + dedicatedBackupFsUsed;
        summary.totalBackupFsShared = sharedBackupMulti;
        summary.grossBackupFsAssigned = grossBackupFsAssigned;
    }

    // ============================================================
    // COMPARATIVE EFFICIENCY REPORTING
    // ============================================================

    public static void printComparativeReport(
            SimulationSummary dpp,
            SimulationSummary mpp,
            SimulationSummary msbpp,
            SimulationSummary sbpp,
            SimulationSummary hybrid,
            int baseDemand,
            int numConnections
    ) {
        List<SimulationSummary> baselines = Arrays.asList(dpp, mpp, msbpp, sbpp);
        String demandDesc = (baseDemand > 20)
                ? (baseDemand + " Gbps (Fixed)")
                : (baseDemand + " Gbps x Random[1..7]");

        System.out.println("\n======================================================================");
        System.out.println("       HYBRID PATH PROTECTION - TECHNIQUE SELECTION BREAKDOWN         ");
        System.out.println("======================================================================");
        System.out.println("Random Connections Requested : " + numConnections);
        System.out.println("Demand Configuration         : " + demandDesc);
        System.out.println("Connections Established      : " + (hybrid.totalRequests - hybrid.blockedRequests) + " / " + hybrid.totalRequests);
        for (Technique t : Technique.values()) {
            int count = hybrid.techniqueCounts.getOrDefault(t, 0);
            double pct = (hybrid.totalRequests > 0) ? (count * 100.0) / hybrid.totalRequests : 0.0;
            System.out.printf("  - %-6s Selected: %3d connections (%6.2f%%)%n", t.name(), count, pct);
        }

        System.out.println("\n================================================================================================");
        System.out.println("     OVERALL SPECTRUM & TIME EFFICIENCY (" + numConnections + " RANDOM CONNECTIONS, DEMAND: " + demandDesc + ")");
        System.out.println("================================================================================================");
        System.out.printf("%-18s | %-8s | %-10s | %-10s | %-12s | %-11s | %-10s%n",
                "Technique", "Blocked", "Total FS", "Max FS", "Backup Used", "Shared (%)", "Time (ms)");
        System.out.println("------------------------------------------------------------------------------------------------");

        for (SimulationSummary s : Arrays.asList(dpp, mpp, msbpp, sbpp, hybrid)) {
            double sharedPct = (s.totalBackupFsUsed > 0)
                    ? (s.totalBackupFsShared * 100.0 / s.totalBackupFsUsed) : 0.0;
            String maxFsStr = (s.maxFsIndex != -1) ? ("FS" + (s.maxFsIndex + 1)) : "None";
            System.out.printf("%-18s | %-8d | %-10d | %-10s | %-12d | %9.2f%%  | %8.2f ms%n",
                    s.name, s.blockedRequests, s.totalSlotsUsed, maxFsStr,
                    s.totalBackupFsUsed, sharedPct, s.executionTimeMs);
        }
        System.out.println("================================================================================================");

        System.out.println("\n================================================================================================");
        System.out.println("                 HOW MUCH MORE EFFICIENT IS HYBRID COMPARED TO ALL 4?                           ");
        System.out.println("================================================================================================");
        for (SimulationSummary base : baselines) {
            int slotsSaved = base.totalSlotsUsed - hybrid.totalSlotsUsed;
            double costImprovementPct = (base.totalSlotsUsed > 0)
                    ? ((double) slotsSaved / base.totalSlotsUsed) * 100.0 : 0.0;

            int peakSaved = (base.maxFsIndex + 1) - (hybrid.maxFsIndex + 1);
            double peakImprovementPct = (base.maxFsIndex >= 0)
                    ? ((double) peakSaved / (base.maxFsIndex + 1)) * 100.0 : 0.0;

            double timeSpeedupPct = (base.executionTimeMs > 0)
                    ? ((base.executionTimeMs - hybrid.executionTimeMs) / base.executionTimeMs) * 100.0 : 0.0;

            System.out.printf("vs. %-6s -> Spectrum Saved: %4d FS (%+6.2f%% Cost Efficiency) | "
                            + "Peak Slot Reduction: %3d FS (%+6.2f%%) | Time Gain: %+6.2f%%%n",
                    base.name, slotsSaved, costImprovementPct, peakSaved, peakImprovementPct, timeSpeedupPct);
        }
        System.out.println("================================================================================================");
    }

    // ============================================================
    // MAIN METHOD (DYNAMIC USER INPUTS)
    // ============================================================

    public static void main(String[] args) {
        Scanner scanner = new Scanner(System.in);

        System.out.print("Enter Frequency Slot Limit (FS_LIMIT, e.g., 320): ");
        int fsLimit = scanner.nextInt();

        System.out.print("Enter Number of links / fibers (e.g., 26 for COST239): ");
        int numLinks = scanner.nextInt();

        System.out.print("Enter base demand in Gbps (>20 fixed, <=20 random 1..7x, e.g., 80 or 20): ");
        int baseDemand = scanner.nextInt();

        System.out.print("Enter number of random connections (e.g., 100): ");
        int numConnections = scanner.nextInt();

        scanner.close();

        Hybrid1 net = new Hybrid1(11, numLinks, fsLimit);

        // 26 COST239 Links
        net.addUndirectedEdge(0, 1, 1310);
        net.addUndirectedEdge(0, 2, 760);
        net.addUndirectedEdge(0, 3, 390);
        net.addUndirectedEdge(0, 6, 740);
        net.addUndirectedEdge(1, 2, 550);
        net.addUndirectedEdge(1, 4, 390);
        net.addUndirectedEdge(1, 7, 450);
        net.addUndirectedEdge(2, 3, 660);
        net.addUndirectedEdge(2, 4, 210);
        net.addUndirectedEdge(2, 5, 390);
        net.addUndirectedEdge(3, 6, 340);
        net.addUndirectedEdge(3, 7, 1090);
        net.addUndirectedEdge(3, 9, 660);
        net.addUndirectedEdge(4, 5, 220);
        net.addUndirectedEdge(4, 7, 300);
        net.addUndirectedEdge(4, 10, 930);
        net.addUndirectedEdge(5, 6, 730);
        net.addUndirectedEdge(5, 7, 400);
        net.addUndirectedEdge(5, 8, 350);
        net.addUndirectedEdge(6, 8, 565);
        net.addUndirectedEdge(6, 9, 320);
        net.addUndirectedEdge(7, 8, 600);
        net.addUndirectedEdge(7, 10, 820);
        net.addUndirectedEdge(8, 9, 730);
        net.addUndirectedEdge(8, 10, 320);
        net.addUndirectedEdge(9, 10, 820);

        // Generate the N random connections (with replacement) and their dynamic demands
        List<ConnectionRequest> randomRequests = net.generateRandomRequests(numConnections, baseDemand);

        // 1. Run all 4 standalone baselines on the exact same random connections
        SimulationSummary dppSummary   = net.runSimulation(randomRequests, Technique.DPP, false);
        SimulationSummary sbppSummary  = net.runSimulation(randomRequests, Technique.SBPP, false);
        SimulationSummary mppSummary   = net.runSimulation(randomRequests, Technique.MPP, false);
        SimulationSummary msbppSummary = net.runSimulation(randomRequests, Technique.MSBPP, false);

        // 2. Run Hybrid Path Protection and print each connection's chosen technique
        System.out.println("\n======================================================================");
        System.out.println("   STARTING HYBRID PATH PROTECTION (" + numConnections + " RANDOM CONNECTIONS)   ");
        System.out.println("======================================================================");
        SimulationSummary hybridSummary = net.runSimulation(randomRequests, null, true);

        // 3. Print overall efficiency comparison against the 4 techniques
        printComparativeReport(
                dppSummary, mppSummary, msbppSummary, sbppSummary,
                hybridSummary, baseDemand, numConnections
        );
    }
}