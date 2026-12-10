package suurballe;

import java.util.*;

public class SharedBackup2 {

    // ============================================================
    // EDGE CLASS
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
            // Displays 1-based node numbers corresponding to the COST239 image
            return (u + 1) + "->" + (v + 1);
        }
    }

    // ============================================================
    // MODULATION CLASS
    // ============================================================

    static class Modulation {
        String name;
        double capacityGbps;

        public Modulation(String name, double capacityGbps) {
            this.name = name;
            this.capacityGbps = capacityGbps;
        }
    }

    // ============================================================
    // PRIORITY QUEUE NODE (For Deterministic Dijkstra)
    // ============================================================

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
            return Integer.compare(this.seq, other.seq); // FIFO Tie-Breaker
        }
    }

    // ============================================================
    // NETWORK VARIABLES & MATRICES
    // ============================================================

    private final int numVertices;
    private final List<Edge> graphEdges;
    private int currentLinkId = 0;

    // Matrices and Tracking for SBPP
    private final int[][] primaryMatrix;
    private final Set<Integer>[][] backupMatrix;
    private final Map<Integer, List<Edge>> primaryPathsRecord;
    
    // Group-tracking for ModifiedBS-style reporting
    private final List<Set<Integer>> dynamicBackupGroups;

    private final int fsLimit;
    private final int numLinks;

    // ============================================================
    // CONSTRUCTOR
    // ============================================================

    @SuppressWarnings("unchecked")
    public SharedBackup2(int numVertices, int numLinks, int fsLimit) {
        this.numVertices = numVertices;
        this.numLinks = numLinks;
        this.fsLimit = fsLimit;
        
        this.graphEdges = new ArrayList<>();
        this.primaryMatrix = new int[numLinks][fsLimit];
        this.backupMatrix = new HashSet[numLinks][fsLimit];
        
        this.primaryPathsRecord = new HashMap<>();
        this.dynamicBackupGroups = new ArrayList<>();

        for (int i = 0; i < numLinks; i++) {
            for (int j = 0; j < fsLimit; j++) {
                backupMatrix[i][j] = new HashSet<>();
            }
        }
    }

    // ============================================================
    // ADD UNDIRECTED PHYSICAL LINK
    // ============================================================

    public void addUndirectedEdge(int u, int v, double weight) {
        if (currentLinkId >= numLinks) {
            System.out.println("Warning: Exceeded initialized number of links.");
            return;
        }
        graphEdges.add(new Edge(u, v, weight, currentLinkId));
        graphEdges.add(new Edge(v, u, weight, currentLinkId));
        currentLinkId++;
    }

    // ============================================================
    // DIJKSTRA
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
        for (int i = 0; i < numVertices; i++) {
            adj.add(new ArrayList<>());
        }
        for (Edge e : activeEdges) {
            adj.get(e.u).add(e);
        }

        while (!pq.isEmpty()) {
            PqNode curr = pq.poll();
            int u = curr.u;
            double currDist = curr.dist;

            if (currDist > dist[u]) continue;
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

        if (dist[destination] == Double.POSITIVE_INFINITY) {
            return null;
        }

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

    // ============================================================
    // BELLMAN-FORD (Handles negative edges in residual graph)
    // ============================================================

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

        if (dist[destination] == Double.POSITIVE_INFINITY) {
            return null;
        }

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

    // ============================================================
    // SUURBALLE / BHANDARI ALGORITHM
    // ============================================================

    public List<List<Edge>> findTwoDisjointPaths(int source, int destination) {
        // STEP 1: Find first shortest path
        List<Edge> p1 = dijkstraShortestPath(source, destination, graphEdges);
        if (p1 == null || p1.isEmpty()) {
            return new ArrayList<>();
        }

        // STEP 2: Construct modified residual graph
        List<Edge> modifiedEdges = new ArrayList<>();
        Set<String> p1EdgesForward = new HashSet<>();
        Set<String> p1EdgesBackward = new HashSet<>();

        for (Edge e : p1) {
            p1EdgesForward.add(e.u + "-" + e.v);
            p1EdgesBackward.add(e.v + "-" + e.u);
        }

        for (Edge e : graphEdges) {
            String edgeStr = e.u + "-" + e.v;

            if (p1EdgesForward.contains(edgeStr)) {
                // Remove forward P1 edge
                continue;
            } else if (p1EdgesBackward.contains(edgeStr)) {
                // Reverse direction represented through negative cost
                modifiedEdges.add(new Edge(e.u, e.v, -e.weight, e.linkId));
            } else {
                modifiedEdges.add(new Edge(e.u, e.v, e.weight, e.linkId));
            }
        }

        // STEP 3: Second shortest path on modified graph
        List<Edge> p2 = bellmanFordShortestPath(source, destination, modifiedEdges);
        if (p2 == null || p2.isEmpty()) {
            return new ArrayList<>();
        }

        // STEP 4: Combine P1 and P2 and cancel reversed edges
        List<Edge> combinedEdges = new ArrayList<>(p1);
        for (Edge e2 : p2) {
            if (e2.weight < 0) {
                // Remove corresponding physical link from P1
                combinedEdges.removeIf(e1 -> e1.linkId == e2.linkId);
            } else {
                combinedEdges.add(e2);
            }
        }

        // STEP 5: Reconstruct final two link-disjoint paths
        return reconstructPaths(source, destination, combinedEdges);
    }

    // ============================================================
    // RECONSTRUCT TWO PATHS
    // ============================================================

    private List<List<Edge>> reconstructPaths(int source, int destination, List<Edge> combinedEdges) {
        List<List<Edge>> allPaths = new ArrayList<>();
        Map<Integer, List<Edge>> adj = new HashMap<>();

        for (Edge e : combinedEdges) {
            adj.computeIfAbsent(e.u, k -> new ArrayList<>()).add(e);
        }

        // Deterministic ordering
        for (List<Edge> edges : adj.values()) {
            edges.sort(Comparator.comparingInt((Edge e) -> e.v).thenComparingInt(e -> e.linkId));
        }

        List<Edge> currentPath = new ArrayList<>();
        Set<Integer> visited = new HashSet<>();
        visited.add(source);

        findAllPaths(source, destination, adj, visited, currentPath, allPaths);

        if (allPaths.size() < 2) {
            return new ArrayList<>();
        }

        List<List<Edge>> bestPair = null;
        double bestTotalCost = Double.POSITIVE_INFINITY;
        int bestTotalHops = Integer.MAX_VALUE;

        for (int i = 0; i < allPaths.size(); i++) {
            for (int j = i + 1; j < allPaths.size(); j++) {
                List<Edge> pathA = allPaths.get(i);
                List<Edge> pathB = allPaths.get(j);

                // Physical link-disjointness
                if (!areLinkDisjoint(pathA, pathB)) {
                    continue;
                }

                double costA = originalPathCost(pathA);
                double costB = originalPathCost(pathB);
                double totalCost = costA + costB;
                int totalHops = pathA.size() + pathB.size();

                boolean better = false;

                // Primary criterion: minimum total path cost
                if (totalCost < bestTotalCost) {
                    better = true;
                } 
                // Secondary: minimum total hops
                else if (Double.compare(totalCost, bestTotalCost) == 0 && totalHops < bestTotalHops) {
                    better = true;
                } 
                // Tertiary: deterministic path ordering
                else if (Double.compare(totalCost, bestTotalCost) == 0 && totalHops == bestTotalHops && bestPair != null) {
                    if (comparePathPairs(pathA, pathB, bestPair.get(0), bestPair.get(1)) < 0) {
                        better = true;
                    }
                }

                if (better || bestPair == null) {
                    bestTotalCost = totalCost;
                    bestTotalHops = totalHops;
                    bestPair = new ArrayList<>();
                    bestPair.add(pathA);
                    bestPair.add(pathB);
                }
            }
        }

        if (bestPair == null) {
            return new ArrayList<>();
        }

        // Lower original path cost = Primary, Higher = Backup
        bestPair.sort(Comparator.comparingDouble(this::originalPathCost));
        return bestPair;
    }

    // ============================================================
    // DFS - FIND ALL SIMPLE PATHS
    // ============================================================

    private void findAllPaths(int current, int destination, Map<Integer, List<Edge>> adj, Set<Integer> visited, List<Edge> currentPath, List<List<Edge>> allPaths) {
        if (current == destination) {
            allPaths.add(new ArrayList<>(currentPath));
            return;
        }

        List<Edge> neighbors = adj.get(current);
        if (neighbors == null) return;

        for (Edge edge : neighbors) {
            int next = edge.v;
            if (visited.contains(next)) continue;

            visited.add(next);
            currentPath.add(edge);

            findAllPaths(next, destination, adj, visited, currentPath, allPaths);

            currentPath.remove(currentPath.size() - 1);
            visited.remove(next);
        }
    }

    // ============================================================
    // PHYSICAL LINK DISJOINTNESS CHECK
    // ============================================================

    private boolean areLinkDisjoint(List<Edge> pathA, List<Edge> pathB) {
        Set<Integer> linksA = new HashSet<>();
        for (Edge e : pathA) {
            linksA.add(e.linkId);
        }
        for (Edge e : pathB) {
            if (linksA.contains(e.linkId)) {
                return false;
            }
        }
        return true;
    }

    // ============================================================
    // ORIGINAL PATH COST
    // ============================================================

    private double originalPathCost(List<Edge> path) {
        double cost = 0;
        for (Edge e : path) {
            cost += e.weight;
        }
        return cost;
    }

    // ============================================================
    // DETERMINISTIC PAIR COMPARISON
    // ============================================================

    private int comparePathPairs(List<Edge> a1, List<Edge> a2, List<Edge> b1, List<Edge> b2) {
        int result = comparePaths(a1, b1);
        if (result != 0) return result;
        return comparePaths(a2, b2);
    }

    private int comparePaths(List<Edge> pathA, List<Edge> pathB) {
        int size = Math.min(pathA.size(), pathB.size());
        for (int i = 0; i < size; i++) {
            int fromA = pathA.get(i).u;
            int fromB = pathB.get(i).u;
            if (fromA != fromB) {
                return Integer.compare(fromA, fromB);
            }
            int toA = pathA.get(i).v;
            int toB = pathB.get(i).v;
            if (toA != toB) {
                return Integer.compare(toA, toB);
            }
        }
        return Integer.compare(pathA.size(), pathB.size());
    }

    // ============================================================
    // MODULATION SELECTION
    // ============================================================

    private Modulation determineModulation(double pathLengthKm) {
        if (pathLengthKm <= 250) {
            return new Modulation("32-QAM", 62.5);
        } else if (pathLengthKm <= 500) {
            return new Modulation("16-QAM", 50.0);
        } else if (pathLengthKm <= 1000) {
            return new Modulation("8-QAM", 37.5);
        } else if (pathLengthKm <= 2000) {
            return new Modulation("QPSK", 25.0);
        } else if (pathLengthKm <= 4000) {
            return new Modulation("BPSK", 12.5);
        } else {
            return null;
        }
    }

    // ============================================================
    // SBPP SPECTRUM METHODS
    // ============================================================

    private int findFreeSpectrumPrimary(List<Edge> path, int requiredFS) {
        for (int startFs = 0; startFs <= fsLimit - requiredFS; startFs++) {
            boolean canAllocate = true;
            for (Edge e : path) {
                for (int offset = 0; offset < requiredFS; offset++) {
                    if (primaryMatrix[e.linkId][startFs + offset] != 0 || 
                        !backupMatrix[e.linkId][startFs + offset].isEmpty()) {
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

    // UNCHANGED SBPP ALGORITHM
    private int findSharedSpectrum(List<Edge> backupPath, int requiredFS, List<Edge> currentPrimary) {
        for (int startFs = 0; startFs <= fsLimit - requiredFS; startFs++) {
            boolean canAllocate = true;
            Set<Integer> existingConnectionIds = new HashSet<>();

            for (Edge edge : backupPath) {
                for (int offset = 0; offset < requiredFS; offset++) {
                    int fs = startFs + offset;

                    if (primaryMatrix[edge.linkId][fs] != 0) {
                        canAllocate = false;
                        break;
                    }

                    existingConnectionIds.addAll(backupMatrix[edge.linkId][fs]);
                }
                if (!canAllocate) {
                    break;
                }
            }

            if (canAllocate) {
                for (int existingConnId : existingConnectionIds) {
                    List<Edge> existingPrimary = primaryPathsRecord.get(existingConnId);

                    if (existingPrimary != null && !areLinkDisjoint(currentPrimary, existingPrimary)) {
                        canAllocate = false;
                        break;
                    }
                }
            }

            if (canAllocate) {
                return startFs;
            }
        }
        return -1;
    }

    private void allocatePrimarySpectrum(List<Edge> path, int startFs, int requiredFS, int connectionId) {
        for (Edge e : path) {
            for (int offset = 0; offset < requiredFS; offset++) {
                primaryMatrix[e.linkId][startFs + offset] = connectionId;
            }
        }
    }

    private void allocateBackupSpectrum(List<Edge> path, int startFs, int requiredFS, int connectionId) {
        for (Edge e : path) {
            for (int offset = 0; offset < requiredFS; offset++) {
                backupMatrix[e.linkId][startFs + offset].add(connectionId);
            }
        }
    }

    private void rollbackPrimaryAllocation(List<Edge> path, int startFs, int requiredFS) {
        for (Edge e : path) {
            for (int offset = 0; offset < requiredFS; offset++) {
                primaryMatrix[e.linkId][startFs + offset] = 0;
            }
        }
    }

    // ============================================================
    // PROCESS ALL DEMANDS
    // ============================================================

    public void processAllDemandsSBPP(int baseDemand) {
        int connectionId = 1;
        final int GUARD_FS = 2; 
        int blockedCount = 0;
        Random rand = new Random();

        for (int src = 0; src < numVertices; src++) {
            for (int dest = 0; dest < numVertices; dest++) {
                if (src == dest) continue;

                int assignedDemand = baseDemand; 
                
                // Randomize demand ONLY if the base demand input is 20
                if (baseDemand == 20) {
                    int randomInt = rand.nextInt(7) + 1;
                    assignedDemand = randomInt * baseDemand;
                }

                System.out.println("--------------------------------------------------");
                System.out.println("Connection #" + connectionId + " | Source: Node " + (src + 1) + " -> Destination: Node " + (dest + 1));
                System.out.println("Demand: " + assignedDemand + " Gbps");

                List<List<Edge>> paths = findTwoDisjointPaths(src, dest);
                
                if (paths.size() < 2) {
                    System.out.println("  -> [BLOCKED] Topology cannot support 2 disjoint paths.");
                    blockedCount++;
                    connectionId++;
                    continue;
                }

                List<Edge> primaryPath = paths.get(0);
                List<Edge> backupPath = paths.get(1);
                
                double primaryDist = originalPathCost(primaryPath);
                double backupDist = originalPathCost(backupPath);
                
                Modulation primaryMod = determineModulation(primaryDist);
                Modulation backupMod = determineModulation(backupDist);

                if (primaryMod == null || backupMod == null) {
                    System.out.println("  -> [BLOCKED] Reach Limits Exceeded.");
                    blockedCount++;
                    connectionId++;
                    continue;
                }

                int primaryFS = (int) Math.ceil(assignedDemand / primaryMod.capacityGbps) + GUARD_FS;
                int backupFS = (int) Math.ceil(assignedDemand / backupMod.capacityGbps) + GUARD_FS;

                // Step 1: Allocate Primary Path (Dedicated)
                int primaryStartFs = findFreeSpectrumPrimary(primaryPath, primaryFS);
                
                if (primaryStartFs != -1) {
                    allocatePrimarySpectrum(primaryPath, primaryStartFs, primaryFS, connectionId);
                    primaryPathsRecord.put(connectionId, primaryPath);
                }

                // Step 2: Allocate Backup Path
                int backupStartFs = -1;

                if (primaryStartFs != -1) {
                    backupStartFs = findSharedSpectrum(
                        backupPath,
                        backupFS,
                        primaryPath
                    );
                }

                // Step 3: Finalize or Rollback
                if (primaryStartFs != -1 && backupStartFs != -1) {
                    // Check if it shares spectrum with any existing connection
                    Set<Integer> overlappingConnections = new HashSet<>();

                    for (Edge edge : backupPath) {
                        for (int offset = 0; offset < backupFS; offset++) {
                            int fs = backupStartFs + offset;
                            overlappingConnections.addAll(backupMatrix[edge.linkId][fs]);
                        }
                    }

                    // Allocate backup
                    allocateBackupSpectrum(backupPath, backupStartFs, backupFS, connectionId);

                    // Track Sharing Sets for ModifiedBS-style reporting
                    int assignedSetIndex = -1;
                    if (!overlappingConnections.isEmpty()) {
                        // Find if any overlapping connection belongs to an existing group
                        for (int i = 0; i < dynamicBackupGroups.size(); i++) {
                            Set<Integer> grp = dynamicBackupGroups.get(i);
                            for (int ovId : overlappingConnections) {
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
                        assignedSetIndex = dynamicBackupGroups.size();
                    }

                    System.out.println("  Primary Path (" + (int) primaryDist + " km): " + primaryPath);
                    System.out.println("    -> Allocated FS: " + primaryStartFs + " to " + (primaryStartFs + primaryFS - 1));
                    System.out.println("  Backup Path (" + (int) backupDist + " km): " + backupPath);
                    System.out.println("    -> Allocated FS: " + backupStartFs + " to " + (backupStartFs + backupFS - 1));

                    if (overlappingConnections.isEmpty()) {
                        System.out.println("    -> Sharing Status: Formed NEW Backup Set " + assignedSetIndex);
                    } else {
                        System.out.println("    -> Sharing Status: Joined EXISTING Backup Set " + assignedSetIndex);
                    }

                    System.out.println("  -> [SUCCESS] SBPP Connection Established.");
                } else {
                    if (primaryStartFs != -1) {
                        rollbackPrimaryAllocation(primaryPath, primaryStartFs, primaryFS);
                        primaryPathsRecord.remove(connectionId);
                    }
                    System.out.println("  -> [BLOCKED] Insufficient Spectrum.");
                    blockedCount++;
                }
                
                connectionId++;
            }
        }
        
        System.out.println("==================================================");
        System.out.println("Simulation Complete.");
        System.out.println("Total Requests: " + (connectionId - 1));
        System.out.println("Blocked Connections: " + blockedCount);
    }

    // ============================================================
    // NEW METRICS PRINTING (Matches ModifiedBS format)
    // ============================================================

    public void printSpectrumMetrics() {
        int totalSlotsUsed = 0;
        int maxFsIndex = -1;
        
        int totalBackupFsUsed = 0;
        int totalBackupFsShared = 0;
        int grossBackupFsAssigned = 0;

        for (int link = 0; link < currentLinkId; link++) {
            for (int fs = 0; fs < fsLimit; fs++) {
                
                boolean isUsed = false;
                
                // Track Primary Usage
                if (primaryMatrix[link][fs] != 0) {
                    isUsed = true;
                }
                
                // Track Backup Usage and Sharing
                int backupSetSize = backupMatrix[link][fs].size();
                if (backupSetSize >= 1) {
                    isUsed = true;
                    totalBackupFsUsed++; // Physical footprint used by backup paths
                    grossBackupFsAssigned += backupSetSize; // Gross allocation before sharing
                    
                    if (backupSetSize > 1) {
                        totalBackupFsShared++; // Physical slot shared by >= 2 backups
                    }
                }

                // Track global max metrics
                if (isUsed) {
                    totalSlotsUsed++;
                    if (fs > maxFsIndex) {
                        maxFsIndex = fs;
                    }
                }
            }
        }

        System.out.println("\n==================================================");
        System.out.println("SPECTRUM UTILIZATION METRICS (SBPP)");
        System.out.println("==================================================");
        System.out.println("Total Frequency Slots Used (across all links): " + totalSlotsUsed);
        
        if (maxFsIndex != -1) {
            System.out.println("Highest Frequency Slot Reached: FS" + (maxFsIndex + 1) + " (Matrix Index: " + maxFsIndex + ")");
        } else {
            System.out.println("Highest Frequency Slot Reached: None (Matrix is empty)");
        }
        
        System.out.println("--------------------------------------------------");
        System.out.println("BACKUP SHARING METRICS");
        System.out.println("--------------------------------------------------");
        System.out.println("1. Total FS footprint used by backup paths: " + totalBackupFsUsed);
        System.out.println("2. Total FS shared by multiple backup paths: " + totalBackupFsShared);
        
        double percentageShared = 0.0;
        if (totalBackupFsUsed > 0) {
            percentageShared = ((double) totalBackupFsShared / totalBackupFsUsed) * 100.0;
        }
        
        System.out.printf("3. Percentage of Backup FS Shared: %.2f%%\n", percentageShared);
        System.out.println("   (Gross backup slots requested before sharing: " + grossBackupFsAssigned + ")");
    }

    public void printBackupGroupsSummary() {
        System.out.println("==================================================");
        System.out.println("BACKUP SHARING SETS SUMMARY");
        System.out.println("==================================================");
        System.out.println("Total Number of Sets: " + dynamicBackupGroups.size());
        System.out.println("--------------------------------------------------");
        for (int i = 0; i < dynamicBackupGroups.size(); i++) {
            System.out.println("Set " + (i + 1) + " Contains Connections: " + dynamicBackupGroups.get(i));
        }
        System.out.println("==================================================");
    }

    // ============================================================
    // MAIN ENTRY POINT
    // ============================================================

    public static void main(String[] args) {
        Scanner scanner = new Scanner(System.in);
        System.out.print("Enter Frequency Slot Limit (FS_LIMIT, e.g., 320): ");
        int fsLimit = scanner.nextInt();
        
        System.out.print("Enter Number of links / fibers (e.g., 26 for COST239): ");
        int numLinks = scanner.nextInt(); 
        
        System.out.print("Enter base demand (in Gbps, e.g., 40): ");
        int baseDemand = scanner.nextInt();
        scanner.close();

        SharedBackup2 net = new SharedBackup2(11, numLinks, fsLimit);

        // 26 links for COST239 topology mapped accurately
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

        System.out.println("\nBeginning processing with SBPP (Matrix Size: " + numLinks + " Links x " + fsLimit + " FS)...\n");
        
        net.processAllDemandsSBPP(baseDemand);
        net.printSpectrumMetrics();
        net.printBackupGroupsSummary();
    }
}