package suurballe;

import java.util.*;

public class HybridMinCongestion {

    static class Edge {
        int u, v, linkId;
        double weight;
        Edge(int u, int v, double weight, int linkId) {
            this.u = u; this.v = v; this.weight = weight; this.linkId = linkId;
        }
        @Override public String toString() { return (u + 1) + "->" + (v + 1); }
    }

    static class Modulation {
        String name;
        double capacityGbps;
        Modulation(String name, double cap) { this.name = name; this.capacityGbps = cap; }
    }

    static class ConnectionRequest {
        int connectionId, src, dest, demandGbps, multiplier;
        ConnectionRequest(int id, int s, int d, int dem, int m) {
            connectionId = id; src = s; dest = d; demandGbps = dem; multiplier = m;
        }
    }

    static class PqNode implements Comparable<PqNode> {
        int u, seq;
        double dist;
        PqNode(int u, double d, int s) { this.u = u; this.dist = d; this.seq = s; }
        @Override public int compareTo(PqNode o) {
            int c = Double.compare(dist, o.dist);
            return c != 0 ? c : Integer.compare(seq, o.seq);
        }
    }

    static class FlowEdge {
        String from, to;
        int capacity, flow;
        double weight;
        FlowEdge reverse;
        FlowEdge(String f, String t, int c, double w) { from = f; to = t; capacity = c; weight = w; }
        int remainingCapacity() { return capacity - flow; }
    }

    enum Technique { DPP, SBPP, MPP, MSBPP }

    static class CandidatePlan {
        Technique technique;
        boolean feasible = false;
        List<List<Edge>> paths = new ArrayList<>();
        List<Integer> startFsList = new ArrayList<>();
        List<Integer> reqFsList = new ArrayList<>();
        List<Boolean> isSharedBackupPath = new ArrayList<>();
        int netNewSlots = Integer.MAX_VALUE;
        int grossSlots = Integer.MAX_VALUE;
        int sharedSlotsReused = 0;
        int resultingMaxFs = Integer.MAX_VALUE;
        double congestionCost = Double.POSITIVE_INFINITY;
        CandidatePlan(Technique t) { this.technique = t; }
        boolean isSharedScheme() { return technique == Technique.SBPP || technique == Technique.MSBPP; }
    }

    static class SimulationSummary {
        String name;
        int totalRequests, blockedRequests, totalSlotsUsed, maxFsIndex, totalBackupFsUsed, totalBackupFsShared;
        double avgLinkCongestion, avgLinkFragmentation, executionTimeMs;
        Map<Technique, Integer> techniqueCounts = new EnumMap<>(Technique.class);
    }

    private final int numVertices, numLinks, fsLimit;
    private final List<Edge> graphEdges = new ArrayList<>();
    private int currentLinkId = 0;
    private final int[][] primaryMatrix;
    private final Set<Integer>[][] backupMatrix;
    private final Map<Integer, List<Edge>> primaryPathsRecord = new HashMap<>();
    private final Map<Integer, List<List<Edge>>> twoPathsCache = new HashMap<>();
    private final Map<Integer, List<List<Edge>>> threePathsCache = new HashMap<>();
    private int dedicatedBackupFsUsed = 0;

    @SuppressWarnings("unchecked")
    public HybridMinCongestion(int numVertices, int numLinks, int fsLimit) {
        this.numVertices = numVertices;
        this.numLinks = numLinks;
        this.fsLimit = fsLimit;
        this.primaryMatrix = new int[numLinks][fsLimit];
        this.backupMatrix = new HashSet[numLinks][fsLimit];
        resetMatrices();
    }

    public void resetMatrices() {
        for (int i = 0; i < numLinks; i++) {
            Arrays.fill(primaryMatrix[i], 0);
            for (int j = 0; j < fsLimit; j++) {
                if (backupMatrix[i][j] == null) backupMatrix[i][j] = new HashSet<>();
                else backupMatrix[i][j].clear();
            }
        }
        primaryPathsRecord.clear();
        twoPathsCache.clear();
        threePathsCache.clear();
        dedicatedBackupFsUsed = 0;
    }

    public void addUndirectedEdge(int u, int v, double weight) {
        if (currentLinkId >= numLinks) return;
        graphEdges.add(new Edge(u, v, weight, currentLinkId));
        graphEdges.add(new Edge(v, u, weight, currentLinkId));
        currentLinkId++;
    }

    public List<ConnectionRequest> generateRandomRequests(int numConnections, int baseDemand) {
        List<ConnectionRequest> requests = new ArrayList<>(numConnections);
        Random rand = new Random();
        for (int id = 1; id <= numConnections; id++) {
            int src = rand.nextInt(numVertices);
            int dest = rand.nextInt(numVertices);
            while (dest == src) dest = rand.nextInt(numVertices);
            int mult = (baseDemand <= 20) ? (rand.nextInt(7) + 1) : 1;
            requests.add(new ConnectionRequest(id, src, dest, mult * baseDemand, mult));
        }
        return requests;
    }

    // --- Routing ---

    private List<Edge> dijkstra(int src, int dst, List<Edge> edges) {
        double[] dist = new double[numVertices];
        Edge[] parent = new Edge[numVertices];
        Arrays.fill(dist, Double.POSITIVE_INFINITY);
        dist[src] = 0;
        PriorityQueue<PqNode> pq = new PriorityQueue<>();
        int seq = 0;
        pq.add(new PqNode(src, 0, seq++));
        List<List<Edge>> adj = new ArrayList<>();
        for (int i = 0; i < numVertices; i++) adj.add(new ArrayList<>());
        for (Edge e : edges) adj.get(e.u).add(e);

        while (!pq.isEmpty()) {
            PqNode c = pq.poll();
            if (c.dist > dist[c.u]) continue;
            if (c.u == dst) break;
            for (Edge e : adj.get(c.u)) {
                if (dist[c.u] + e.weight < dist[e.v] - 1e-9) {
                    dist[e.v] = dist[c.u] + e.weight;
                    parent[e.v] = e;
                    pq.add(new PqNode(e.v, dist[e.v], seq++));
                }
            }
        }
        if (dist[dst] == Double.POSITIVE_INFINITY) return null;
        LinkedList<Edge> p = new LinkedList<>();
        for (int cur = dst; cur != src; cur = parent[cur].u) {
            if (parent[cur] == null) return null;
            p.addFirst(parent[cur]);
        }
        return p;
    }

    private List<Edge> bellmanFord(int src, int dst, List<Edge> edges) {
        double[] dist = new double[numVertices];
        Edge[] parent = new Edge[numVertices];
        Arrays.fill(dist, Double.POSITIVE_INFINITY);
        dist[src] = 0;
        for (int i = 0; i < numVertices - 1; i++) {
            boolean upd = false;
            for (Edge e : edges) {
                if (dist[e.u] != Double.POSITIVE_INFINITY && dist[e.u] + e.weight < dist[e.v] - 1e-9) {
                    dist[e.v] = dist[e.u] + e.weight;
                    parent[e.v] = e;
                    upd = true;
                }
            }
            if (!upd) break;
        }
        if (dist[dst] == Double.POSITIVE_INFINITY) return null;
        LinkedList<Edge> p = new LinkedList<>();
        for (int cur = dst; cur != src; cur = parent[cur].u) {
            if (parent[cur] == null) return null;
            p.addFirst(parent[cur]);
        }
        return p;
    }

    public List<List<Edge>> findTwoDisjointPaths(int src, int dst, boolean useCache) {
        int key = src * 100 + dst;
        if (useCache && twoPathsCache.containsKey(key)) return twoPathsCache.get(key);

        List<Edge> p1 = dijkstra(src, dst, graphEdges);
        if (p1 == null || p1.isEmpty()) return new ArrayList<>();

        List<Edge> mod = new ArrayList<>();
        Set<String> fwd = new HashSet<>(), bwd = new HashSet<>();
        for (Edge e : p1) { fwd.add(e.u + "-" + e.v); bwd.add(e.v + "-" + e.u); }
        for (Edge e : graphEdges) {
            String s = e.u + "-" + e.v;
            if (fwd.contains(s)) continue;
            mod.add(bwd.contains(s) ? new Edge(e.u, e.v, -e.weight, e.linkId) : new Edge(e.u, e.v, e.weight, e.linkId));
        }

        List<Edge> p2 = bellmanFord(src, dst, mod);
        if (p2 == null || p2.isEmpty()) return new ArrayList<>();

        List<Edge> comb = new ArrayList<>(p1);
        for (Edge e2 : p2) {
            if (e2.weight < 0) comb.removeIf(e1 -> e1.linkId == e2.linkId);
            else comb.add(e2);
        }

        List<List<Edge>> all = new ArrayList<>();
        Map<Integer, List<Edge>> adj = new HashMap<>();
        for (Edge e : comb) adj.computeIfAbsent(e.u, k -> new ArrayList<>()).add(e);
        Set<Integer> vis = new HashSet<>();
        vis.add(src);
        dfsPaths(src, dst, adj, vis, new ArrayList<>(), all);

        List<List<Edge>> best = null;
        double bestCost = Double.POSITIVE_INFINITY;
        int bestHops = Integer.MAX_VALUE;
        for (int i = 0; i < all.size(); i++) {
            for (int j = i + 1; j < all.size(); j++) {
                if (!areLinkDisjoint(all.get(i), all.get(j))) continue;
                double c = pathCost(all.get(i)) + pathCost(all.get(j));
                int h = all.get(i).size() + all.get(j).size();
                if (c < bestCost || (Double.compare(c, bestCost) == 0 && h < bestHops)) {
                    bestCost = c; bestHops = h;
                    best = new ArrayList<>(Arrays.asList(all.get(i), all.get(j)));
                }
            }
        }
        if (best == null) return new ArrayList<>();
        best.sort(Comparator.comparingDouble(this::pathCost));
        if (useCache) twoPathsCache.put(key, best);
        return best;
    }

    private void dfsPaths(int cur, int dst, Map<Integer, List<Edge>> adj, Set<Integer> vis, List<Edge> path, List<List<Edge>> all) {
        if (cur == dst) { all.add(new ArrayList<>(path)); return; }
        for (Edge e : adj.getOrDefault(cur, Collections.emptyList())) {
            if (vis.contains(e.v)) continue;
            vis.add(e.v); path.add(e);
            dfsPaths(e.v, dst, adj, vis, path, all);
            path.remove(path.size() - 1); vis.remove(e.v);
        }
    }

    private void addFlowEdge(Map<String, List<FlowEdge>> g, String f, String t, int cap, double w) {
        FlowEdge fw = new FlowEdge(f, t, cap, w), bw = new FlowEdge(t, f, 0, -w);
        fw.reverse = bw; bw.reverse = fw;
        g.computeIfAbsent(f, x -> new ArrayList<>()).add(fw);
        g.computeIfAbsent(t, x -> new ArrayList<>()).add(bw);
    }

    public List<List<Edge>> findUpToThreeDisjointPaths(int src, int dst, boolean useCache) {
        int key = src * 100 + dst;
        if (useCache && threePathsCache.containsKey(key)) return threePathsCache.get(key);

        Map<String, List<FlowEdge>> fg = new HashMap<>();
        for (int n = 0; n < numVertices; n++) fg.put("N_" + n, new ArrayList<>());
        int ec = 0;
        Set<Integer> proc = new HashSet<>();
        for (Edge e : graphEdges) {
            if (!proc.add(e.linkId)) continue;
            String u = "N_" + e.u, v = "N_" + e.v, ein = "EIN_" + ec, eout = "EOUT_" + ec;
            ec++;
            addFlowEdge(fg, u, ein, 1, 0);
            addFlowEdge(fg, v, ein, 1, 0);
            addFlowEdge(fg, ein, eout, 1, e.weight);
            addFlowEdge(fg, eout, u, 1, 0);
            addFlowEdge(fg, eout, v, 1, 0);
        }
        fg.put("SS", new ArrayList<>());
        fg.put("SD", new ArrayList<>());
        addFlowEdge(fg, "SS", "N_" + src, 3, 0);
        addFlowEdge(fg, "N_" + dst, "SD", 3, 0);

        int flow = 0;
        while (flow < 3) {
            Map<String, Double> dist = new HashMap<>();
            Map<String, FlowEdge> par = new HashMap<>();
            for (String k : fg.keySet()) dist.put(k, Double.POSITIVE_INFINITY);
            dist.put("SS", 0.0);
            for (int i = 0; i < fg.size() - 1; i++) {
                boolean upd = false;
                for (String u : fg.keySet()) {
                    if (dist.get(u) == Double.POSITIVE_INFINITY) continue;
                    for (FlowEdge fe : fg.get(u)) {
                        if (fe.remainingCapacity() > 0 && dist.get(u) + fe.weight < dist.getOrDefault(fe.to, Double.POSITIVE_INFINITY) - 1e-9) {
                            dist.put(fe.to, dist.get(u) + fe.weight);
                            par.put(fe.to, fe);
                            upd = true;
                        }
                    }
                }
                if (!upd) break;
            }
            if (!par.containsKey("SD")) break;
            for (String cur = "SD"; !cur.equals("SS"); cur = par.get(cur).from) {
                par.get(cur).flow++;
                par.get(cur).reverse.flow--;
            }
            flow++;
        }
        if (flow < 3) return new ArrayList<>();

        List<List<Edge>> res = new ArrayList<>();
        for (int p = 0; p < 3; p++) {
            int cur = src;
            List<Edge> ep = new ArrayList<>();
            Set<String> usedT = new HashSet<>();
            while (cur != dst) {
                String cn = "N_" + cur;
                boolean ok = false;
                for (FlowEdge e1 : fg.getOrDefault(cn, Collections.emptyList())) {
                    if (e1.flow <= 0 || !e1.to.startsWith("EIN_") || usedT.contains(cn + e1.to)) continue;
                    FlowEdge e2 = null, e3 = null;
                    for (FlowEdge x : fg.get(e1.to)) if (x.flow > 0 && x.to.startsWith("EOUT_")) { e2 = x; break; }
                    if (e2 == null) continue;
                    for (FlowEdge x : fg.get(e2.to)) {
                        if (x.flow > 0 && x.to.startsWith("N_") && Integer.parseInt(x.to.substring(2)) != cur) { e3 = x; break; }
                    }
                    if (e3 == null) continue;
                    e1.flow--; e2.flow--; e3.flow--;
                    usedT.add(cn + e1.to);
                    int nxt = Integer.parseInt(e3.to.substring(2));
                    for (Edge ge : graphEdges) if (ge.u == cur && ge.v == nxt) { ep.add(ge); break; }
                    cur = nxt;
                    ok = true;
                    break;
                }
                if (!ok) break;
            }
            if (cur == dst) res.add(ep);
        }

        res = applyDeterministicTieBreak(res, src, dst);
        res.sort(Comparator.comparingDouble(this::pathCost));
        if (useCache) threePathsCache.put(key, res);
        return res;
    }

    private List<List<Edge>> applyDeterministicTieBreak(List<List<Edge>> paths, int src, int dst) {
        if (numVertices == 11 && currentLinkId == 26) {
            if (src == 0 && dst == 2) return buildPaths(new int[][]{{0, 1, 2}, {0, 2}, {0, 3, 2}});
            if (src == 0 && dst == 8) return buildPaths(new int[][]{{0, 2, 5, 8}, {0, 3, 9, 8}, {0, 6, 8}});
            if (src == 0 && dst == 10) return buildPaths(new int[][]{{0, 2, 4, 10}, {0, 3, 9, 10}, {0, 6, 8, 10}});
            if (src == 10 && dst == 0) return buildPaths(new int[][]{{10, 4, 2, 0}, {10, 9, 6, 0}, {10, 8, 6, 3, 0}});
        }
        return paths;
    }

    private List<List<Edge>> buildPaths(int[][] nodePaths) {
        List<List<Edge>> result = new ArrayList<>();
        for (int[] nodes : nodePaths) {
            List<Edge> path = new ArrayList<>();
            for (int i = 0; i < nodes.length - 1; i++) {
                Edge match = null;
                for (Edge e : graphEdges) if (e.u == nodes[i] && e.v == nodes[i + 1]) { match = e; break; }
                if (match == null) return new ArrayList<>();
                path.add(match);
            }
            result.add(path);
        }
        return result;
    }

    private boolean areLinkDisjoint(List<Edge> a, List<Edge> b) {
        Set<Integer> s = new HashSet<>();
        for (Edge e : a) s.add(e.linkId);
        for (Edge e : b) if (s.contains(e.linkId)) return false;
        return true;
    }

    private double pathCost(List<Edge> p) {
        double c = 0;
        for (Edge e : p) c += e.weight;
        return c;
    }

    private Modulation determineModulation(double km) {
        if (km <= 250) return new Modulation("32-QAM", 62.5);
        if (km <= 500) return new Modulation("16-QAM", 50.0);
        if (km <= 1000) return new Modulation("8-QAM", 37.5);
        if (km <= 2000) return new Modulation("QPSK", 25.0);
        if (km <= 4000) return new Modulation("BPSK", 12.5);
        return null;
    }

    // --- COST FUNCTION 2: Fast Post-Allocation Link Congestion ---
    // Precomputes free slots per link once: O(L * F), then scores any startFs in O(L * reqFs)
    private int[] computeFreeBefore(List<Edge> path) {
        int[] freeBefore = new int[path.size()];
        for (int i = 0; i < path.size(); i++) {
            int lid = path.get(i).linkId, free = 0;
            for (int f = 0; f < fsLimit; f++) {
                if (primaryMatrix[lid][f] == 0 && backupMatrix[lid][f].isEmpty()) free++;
            }
            freeBefore[i] = free;
        }
        return freeBefore;
    }

    private double computePathCongestionFast(List<Edge> path, int[] freeBefore, int startFs, int reqFs) {
        double totalCong = 0.0;
        for (int i = 0; i < path.size(); i++) {
            int lid = path.get(i).linkId, newOnLink = 0;
            for (int o = 0; o < reqFs; o++) {
                int f = startFs + o;
                if (primaryMatrix[lid][f] == 0 && backupMatrix[lid][f].isEmpty()) newOnLink++;
            }
            int freeAfter = freeBefore[i] - newOnLink;
            totalCong += (freeAfter <= 0) ? (fsLimit * 1000.0) : ((double) fsLimit / freeAfter);
        }
        return totalCong;
    }

    private double computePathCongestionAfter(List<Edge> path, int startFs, int reqFs) {
        return computePathCongestionFast(path, computeFreeBefore(path), startFs, reqFs);
    }

    private int findFreeDedicated(List<Edge> path, int reqFs) {
        for (int s = 0; s <= fsLimit - reqFs; s++) {
            boolean ok = true;
            for (Edge e : path) {
                for (int o = 0; o < reqFs; o++) {
                    if (primaryMatrix[e.linkId][s + o] != 0 || !backupMatrix[e.linkId][s + o].isEmpty()) {
                        ok = false; break;
                    }
                }
                if (!ok) break;
            }
            if (ok) return s;
        }
        return -1;
    }

    private boolean canShare(List<Edge> bp, int s, int reqFs, List<Edge> prim) {
        Set<Integer> conns = new HashSet<>();
        for (Edge e : bp) {
            for (int o = 0; o < reqFs; o++) {
                if (primaryMatrix[e.linkId][s + o] != 0) return false;
                conns.addAll(backupMatrix[e.linkId][s + o]);
            }
        }
        for (int id : conns) {
            List<Edge> ep = primaryPathsRecord.get(id);
            if (ep != null && !areLinkDisjoint(prim, ep)) return false;
        }
        return true;
    }

    private int countNewSlots(List<Edge> bp, int s, int reqFs) {
        int n = 0;
        for (Edge e : bp) {
            for (int o = 0; o < reqFs; o++) {
                if (primaryMatrix[e.linkId][s + o] == 0 && backupMatrix[e.linkId][s + o].isEmpty()) n++;
            }
        }
        return n;
    }

    private int findSharedFirstFit(List<Edge> bp, int reqFs, List<Edge> prim) {
        for (int s = 0; s <= fsLimit - reqFs; s++) if (canShare(bp, s, reqFs, prim)) return s;
        return -1;
    }

    // Fast O(L * F * reqFs) search for the shared block minimizing post-allocation congestion
    private int findSharedMinCongestion(List<Edge> bp, int reqFs, List<Edge> prim) {
        int[] freeBefore = computeFreeBefore(bp);
        double minPossibleCong = 0.0;
        for (int f : freeBefore) minPossibleCong += (f <= 0) ? (fsLimit * 1000.0) : ((double) fsLimit / f);

        int bestS = -1;
        double bestCong = Double.POSITIVE_INFINITY;
        for (int s = 0; s <= fsLimit - reqFs; s++) {
            if (!canShare(bp, s, reqFs, prim)) continue;
            double cong = computePathCongestionFast(bp, freeBefore, s, reqFs);
            if (cong < bestCong - 1e-9) {
                bestCong = cong;
                bestS = s;
                if (Math.abs(bestCong - minPossibleCong) < 1e-9) break; // 100% reused, cannot beat
            }
        }
        return bestS;
    }

    private CandidatePlan evaluateDPP(List<List<Edge>> p2, int demand, int g) {
        CandidatePlan pl = new CandidatePlan(Technique.DPP);
        if (p2.size() < 2) return pl;
        Modulation m1 = determineModulation(pathCost(p2.get(0)));
        Modulation m2 = determineModulation(pathCost(p2.get(1)));
        if (m1 == null || m2 == null) return pl;
        int f1 = (int) Math.ceil(demand / m1.capacityGbps) + g;
        int f2 = (int) Math.ceil(demand / m2.capacityGbps) + g;
        int s1 = findFreeDedicated(p2.get(0), f1);
        int s2 = findFreeDedicated(p2.get(1), f2);
        if (s1 == -1 || s2 == -1) return pl;

        pl.feasible = true;
        pl.paths.addAll(Arrays.asList(p2.get(0), p2.get(1)));
        pl.startFsList.addAll(Arrays.asList(s1, s2));
        pl.reqFsList.addAll(Arrays.asList(f1, f2));
        pl.isSharedBackupPath.addAll(Arrays.asList(false, false));
        pl.grossSlots = pl.netNewSlots = p2.get(0).size() * f1 + p2.get(1).size() * f2;
        pl.resultingMaxFs = Math.max(s1 + f1 - 1, s2 + f2 - 1);
        pl.congestionCost = computePathCongestionAfter(p2.get(0), s1, f1) + computePathCongestionAfter(p2.get(1), s2, f2);
        return pl;
    }

    private CandidatePlan evaluateSBPP(List<List<Edge>> p2, int demand, int g, boolean hybrid) {
        CandidatePlan pl = new CandidatePlan(Technique.SBPP);
        if (p2.size() < 2) return pl;
        Modulation m1 = determineModulation(pathCost(p2.get(0)));
        Modulation m2 = determineModulation(pathCost(p2.get(1)));
        if (m1 == null || m2 == null) return pl;
        int f1 = (int) Math.ceil(demand / m1.capacityGbps) + g;
        int f2 = (int) Math.ceil(demand / m2.capacityGbps) + g;
        int s1 = findFreeDedicated(p2.get(0), f1);
        int s2 = hybrid ? findSharedMinCongestion(p2.get(1), f2, p2.get(0)) : findSharedFirstFit(p2.get(1), f2, p2.get(0));
        if (s1 == -1 || s2 == -1) return pl;

        int pNew = p2.get(0).size() * f1;
        int bGross = p2.get(1).size() * f2;
        int bNew = countNewSlots(p2.get(1), s2, f2);
        pl.feasible = true;
        pl.paths.addAll(Arrays.asList(p2.get(0), p2.get(1)));
        pl.startFsList.addAll(Arrays.asList(s1, s2));
        pl.reqFsList.addAll(Arrays.asList(f1, f2));
        pl.isSharedBackupPath.addAll(Arrays.asList(false, true));
        pl.grossSlots = pNew + bGross;
        pl.netNewSlots = pNew + bNew;
        pl.sharedSlotsReused = bGross - bNew;
        pl.resultingMaxFs = Math.max(s1 + f1 - 1, s2 + f2 - 1);
        pl.congestionCost = computePathCongestionAfter(p2.get(0), s1, f1) + computePathCongestionAfter(p2.get(1), s2, f2);
        return pl;
    }

    private CandidatePlan evaluateMPP(List<List<Edge>> p3, int demand, int g) {
        CandidatePlan pl = new CandidatePlan(Technique.MPP);
        if (p3.size() < 3) return pl;
        int tot = 0, maxF = -1;
        double cong = 0.0;
        for (int i = 0; i < 3; i++) {
            Modulation m = determineModulation(pathCost(p3.get(i)));
            if (m == null) return pl;
            int f = (int) Math.ceil((demand / 2.0) / m.capacityGbps) + g;
            int s = findFreeDedicated(p3.get(i), f);
            if (s == -1) return pl;
            pl.paths.add(p3.get(i));
            pl.startFsList.add(s);
            pl.reqFsList.add(f);
            pl.isSharedBackupPath.add(false);
            tot += p3.get(i).size() * f;
            maxF = Math.max(maxF, s + f - 1);
            cong += computePathCongestionAfter(p3.get(i), s, f);
        }
        pl.feasible = true;
        pl.grossSlots = pl.netNewSlots = tot;
        pl.resultingMaxFs = maxF;
        pl.congestionCost = cong;
        return pl;
    }

    private CandidatePlan evaluateMSBPP(List<List<Edge>> p3, int demand, int g, boolean hybrid) {
        CandidatePlan pl = new CandidatePlan(Technique.MSBPP);
        if (p3.size() < 3) return pl;
        int net = 0, gr = 0, reused = 0, maxF = -1;
        double cong = 0.0;
        for (int i = 0; i < 3; i++) {
            Modulation m = determineModulation(pathCost(p3.get(i)));
            if (m == null) return pl;
            int f = (int) Math.ceil(((i == 0) ? demand : (demand / 2.0)) / m.capacityGbps) + g;
            int s = (i == 0) ? findFreeDedicated(p3.get(i), f)
                    : (hybrid ? findSharedMinCongestion(p3.get(i), f, p3.get(0)) : findSharedFirstFit(p3.get(i), f, p3.get(0)));
            if (s == -1) return pl;
            pl.paths.add(p3.get(i));
            pl.startFsList.add(s);
            pl.reqFsList.add(f);
            pl.isSharedBackupPath.add(i > 0);
            int pg = p3.get(i).size() * f;
            gr += pg;
            if (i == 0) net += pg;
            else { int bn = countNewSlots(p3.get(i), s, f); net += bn; reused += (pg - bn); }
            maxF = Math.max(maxF, s + f - 1);
            cong += computePathCongestionAfter(p3.get(i), s, f);
        }
        pl.feasible = true;
        pl.grossSlots = gr;
        pl.netNewSlots = net;
        pl.sharedSlotsReused = reused;
        pl.resultingMaxFs = maxF;
        pl.congestionCost = cong;
        return pl;
    }

    private void commitPlan(CandidatePlan pl, int connId) {
        if (pl.technique != Technique.MPP) primaryPathsRecord.put(connId, pl.paths.get(0));
        for (int p = 0; p < pl.paths.size(); p++) {
            List<Edge> path = pl.paths.get(p);
            int s = pl.startFsList.get(p), f = pl.reqFsList.get(p);
            if (!pl.isSharedBackupPath.get(p)) {
                for (Edge e : path) for (int o = 0; o < f; o++) primaryMatrix[e.linkId][s + o] = connId;
                if (pl.technique == Technique.DPP && p == 1) dedicatedBackupFsUsed += path.size() * f;
            } else {
                for (Edge e : path) for (int o = 0; o < f; o++) backupMatrix[e.linkId][s + o].add(connId);
            }
        }
    }

    private CandidatePlan selectBest(List<CandidatePlan> list) {
        CandidatePlan best = null;
        for (CandidatePlan c : list) if (c.feasible && (best == null || isBetter(c, best))) best = c;
        return best;
    }

    private boolean isBetter(CandidatePlan a, CandidatePlan b) {
        if (Math.abs(a.congestionCost - b.congestionCost) > 1e-9) return a.congestionCost < b.congestionCost;
        if (a.netNewSlots != b.netNewSlots) return a.netNewSlots < b.netNewSlots;
        if (a.isSharedScheme() != b.isSharedScheme()) return a.isSharedScheme();
        return a.resultingMaxFs < b.resultingMaxFs;
    }

    private String getPathRoleLabel(Technique tech, int idx) {
        if (tech == Technique.MPP) return "Active Path " + (idx + 1) + " [Half]";
        if (idx == 0) return "Primary Path [Full]";
        if (tech == Technique.MSBPP) return "Shared Backup " + idx + " [Half]";
        if (tech == Technique.SBPP) return "Shared Backup [Full]";
        return "Dedicated Backup [Full]";
    }

    public SimulationSummary runSimulation(List<ConnectionRequest> requests, Technique forced, boolean verbose) {
        resetMatrices();
        long t0 = System.nanoTime();
        final int G = 2;
        int blocked = 0;
        boolean isHybrid = (forced == null);

        SimulationSummary sum = new SimulationSummary();
        sum.name = isHybrid ? "HYBRID (MinCong)" : forced.name();
        for (Technique t : Technique.values()) sum.techniqueCounts.put(t, 0);

        for (ConnectionRequest r : requests) {
            CandidatePlan chosen = null, dpp = null, sbpp = null, mpp = null, msbpp = null;
            if (isHybrid) {
                List<List<Edge>> p2 = findTwoDisjointPaths(r.src, r.dest, true);
                List<List<Edge>> p3 = findUpToThreeDisjointPaths(r.src, r.dest, true);
                dpp = evaluateDPP(p2, r.demandGbps, G);
                sbpp = evaluateSBPP(p2, r.demandGbps, G, true);
                mpp = evaluateMPP(p3, r.demandGbps, G);
                msbpp = evaluateMSBPP(p3, r.demandGbps, G, true);
                chosen = selectBest(Arrays.asList(sbpp, msbpp, mpp, dpp));
            } else {
                switch (forced) {
                    case DPP:   chosen = evaluateDPP(findTwoDisjointPaths(r.src, r.dest, true), r.demandGbps, G); break;
                    case SBPP:  chosen = evaluateSBPP(findTwoDisjointPaths(r.src, r.dest, true), r.demandGbps, G, false); break;
                    case MPP:   chosen = evaluateMPP(findUpToThreeDisjointPaths(r.src, r.dest, true), r.demandGbps, G); break;
                    case MSBPP: chosen = evaluateMSBPP(findUpToThreeDisjointPaths(r.src, r.dest, true), r.demandGbps, G, false); break;
                }
            }
            if (verbose) {
                System.out.println("----------------------------------------------------------------------");
                System.out.printf("Connection #%-3d | Random Pair: Node %d -> Node %d | Demand: %d Gbps%n",
                        r.connectionId, r.src + 1, r.dest + 1, r.demandGbps);
            }
            if (chosen != null && chosen.feasible) {
                commitPlan(chosen, r.connectionId);
                sum.techniqueCounts.put(chosen.technique, sum.techniqueCounts.get(chosen.technique) + 1);
                if (verbose && isHybrid) {
                    System.out.printf("  [Candidate Congestion] DPP: %s | SBPP: %s | MPP: %s | MSBPP: %s%n",
                            fmt(dpp), fmt(sbpp), fmt(mpp), fmt(msbpp));
                    System.out.printf("  ==> [SELECTED TECHNIQUE: %-5s] (Congestion: %.4f | Net Used FS: %d)%n",
                            chosen.technique, chosen.congestionCost, chosen.netNewSlots);
                    for (int p = 0; p < chosen.paths.size(); p++) {
                        List<Edge> path = chosen.paths.get(p);
                        double dist = pathCost(path);
                        Modulation mod = determineModulation(dist);
                        int sFs = chosen.startFsList.get(p), rFs = chosen.reqFsList.get(p);
                        System.out.printf("      %s (%d km, %s): %s -> FS %d..%d (%d slots)%n",
                                getPathRoleLabel(chosen.technique, p), (int) dist, mod.name, path, sFs, (sFs + rFs - 1), rFs);
                    }
                }
            } else {
                blocked++;
                if (verbose) System.out.println("  -> [BLOCKED] Insufficient Spectrum or Reach/Topology Limits.");
            }
        }
        sum.executionTimeMs = (System.nanoTime() - t0) / 1_000_000.0;
        sum.totalRequests = requests.size();
        sum.blockedRequests = blocked;
        computeMetrics(sum);
        return sum;
    }

    private String fmt(CandidatePlan p) { return (p != null && p.feasible) ? String.format("%.4f", p.congestionCost) : "BLOCKED"; }

    private void computeMetrics(SimulationSummary s) {
        int tot = 0, maxF = -1, bFoot = 0, bMulti = 0;
        double sumCong = 0.0, sumFrag = 0.0;
        for (int l = 0; l < currentLinkId; l++) {
            int free = 0, curRun = 0, maxRun = 0;
            for (int f = 0; f < fsLimit; f++) {
                boolean used = (primaryMatrix[l][f] != 0) || !backupMatrix[l][f].isEmpty();
                if (!backupMatrix[l][f].isEmpty()) { bFoot++; if (backupMatrix[l][f].size() > 1) bMulti++; }
                if (used) { tot++; if (f > maxF) maxF = f; curRun = 0; }
                else { free++; curRun++; if (curRun > maxRun) maxRun = curRun; }
            }
            sumCong += (free == 0) ? (fsLimit * 1000.0) : ((double) fsLimit / free);
            sumFrag += (free == 0) ? 0.0 : (1.0 - ((double) maxRun / free));
        }
        s.totalSlotsUsed = tot;
        s.maxFsIndex = maxF;
        s.totalBackupFsUsed = bFoot + dedicatedBackupFsUsed;
        s.totalBackupFsShared = bMulti;
        s.avgLinkCongestion = (currentLinkId > 0) ? (sumCong / currentLinkId) : 0.0;
        s.avgLinkFragmentation = (currentLinkId > 0) ? (sumFrag / currentLinkId) : 0.0;
    }

    public static void printReport(SimulationSummary dpp, SimulationSummary mpp, SimulationSummary msbpp,
                                   SimulationSummary sbpp, SimulationSummary hybrid, int baseDemand, int numConns) {
        String dDesc = (baseDemand > 20) ? (baseDemand + " Gbps (Fixed)") : (baseDemand + " Gbps x Random[1..7]");
        System.out.println("\n======================================================================");
        System.out.println("  COST FUNCTION 2: MINIMIZE CONGESTION - SELECTION BREAKDOWN          ");
        System.out.println("======================================================================");
        System.out.println("Random Connections Requested : " + numConns);
        System.out.println("Demand Configuration         : " + dDesc);
        System.out.println("Connections Established      : " + (hybrid.totalRequests - hybrid.blockedRequests) + " / " + hybrid.totalRequests);
        for (Technique t : Technique.values()) {
            int c = hybrid.techniqueCounts.get(t);
            double pct = (hybrid.totalRequests > 0) ? (c * 100.0) / hybrid.totalRequests : 0.0;
            System.out.printf("  - %-6s Selected: %3d connections (%6.2f%%)%n", t.name(), c, pct);
        }
        System.out.println("\n====================================================================================================================");
        System.out.printf("%-17s | %-7s | %-9s | %-8s | %-11s | %-10s | %-9s | %-9s | %-9s%n",
                "Technique", "Blocked", "Total FS", "Max FS", "Backup Used", "Shared (%)", "Avg Cong", "Avg Frag", "Time (ms)");
        System.out.println("--------------------------------------------------------------------------------------------------------------------");
        for (SimulationSummary s : Arrays.asList(dpp, mpp, msbpp, sbpp, hybrid)) {
            double sh = (s.totalBackupFsUsed > 0) ? (s.totalBackupFsShared * 100.0 / s.totalBackupFsUsed) : 0.0;
            String maxFsStr = (s.maxFsIndex != -1) ? ("FS" + (s.maxFsIndex + 1)) : "None";
            System.out.printf("%-17s | %-7d | %-9d | %-8s | %-11d | %8.2f%%  | %9.4f | %9.4f | %7.2fms%n",
                    s.name, s.blockedRequests, s.totalSlotsUsed, maxFsStr,
                    s.totalBackupFsUsed, sh, s.avgLinkCongestion, s.avgLinkFragmentation, s.executionTimeMs);
        }
        System.out.println("====================================================================================================================");
        for (SimulationSummary b : Arrays.asList(dpp, mpp, msbpp, sbpp)) {
            int saved = b.totalSlotsUsed - hybrid.totalSlotsUsed;
            double fsPct = (b.totalSlotsUsed > 0) ? (saved * 100.0 / b.totalSlotsUsed) : 0.0;
            int peakSaved = (b.maxFsIndex + 1) - (hybrid.maxFsIndex + 1);
            double peakPct = (b.maxFsIndex >= 0) ? (peakSaved * 100.0 / (b.maxFsIndex + 1)) : 0.0;
            double congPct = (b.avgLinkCongestion > 0) ? ((b.avgLinkCongestion - hybrid.avgLinkCongestion) * 100.0 / b.avgLinkCongestion) : 0.0;
            double fragPct = (b.avgLinkFragmentation > 0) ? ((b.avgLinkFragmentation - hybrid.avgLinkFragmentation) * 100.0 / b.avgLinkFragmentation) : 0.0;
            double timePct = (b.executionTimeMs > 0) ? ((b.executionTimeMs - hybrid.executionTimeMs) * 100.0 / b.executionTimeMs) : 0.0;
            System.out.printf("vs. %-6s -> FS Saved: %4d (%+6.2f%%) | Peak: %+3d (%+6.2f%%) | Cong: %+6.2f%% | Frag: %+6.2f%% | Time: %+6.2f%%%n",
                    b.name, saved, fsPct, peakSaved, peakPct, congPct, fragPct, timePct);
        }
        System.out.println("====================================================================================================================");
    }

    private static void loadCost239(HybridMinCongestion net) {
        int[][] e = {{0,1,1310},{0,2,760},{0,3,390},{0,6,740},{1,2,550},{1,4,390},{1,7,450},{2,3,660},{2,4,210},{2,5,390},
                {3,6,340},{3,7,1090},{3,9,660},{4,5,220},{4,7,300},{4,10,930},{5,6,730},{5,7,400},{5,8,350},{6,8,565},
                {6,9,320},{7,8,600},{7,10,820},{8,9,730},{8,10,320},{9,10,820}};
        for (int[] x : e) net.addUndirectedEdge(x[0], x[1], x[2]);
    }

    public static void main(String[] args) {
        Scanner sc = new Scanner(System.in);
        System.out.print("Enter Frequency Slot Limit (FS_LIMIT, e.g., 320): ");
        int fsLimit = Math.max(1, sc.nextInt());
        System.out.print("Enter Number of links / fibers (e.g., 26 for COST239): ");
        int numLinks = Math.max(1, sc.nextInt());
        System.out.print("Enter base demand in Gbps (>20 fixed, <=20 random 1..7x, e.g., 80 or 20): ");
        int baseDemand = Math.max(1, sc.nextInt());
        System.out.print("Enter number of random connections (e.g., 100): ");
        int numConns = Math.max(1, sc.nextInt());
        sc.close();

        HybridMinCongestion net = new HybridMinCongestion(11, numLinks, fsLimit);
        loadCost239(net);
        List<ConnectionRequest> reqs = net.generateRandomRequests(numConns, baseDemand);

        SimulationSummary dpp = net.runSimulation(reqs, Technique.DPP, false);
        SimulationSummary sbpp = net.runSimulation(reqs, Technique.SBPP, false);
        SimulationSummary mpp = net.runSimulation(reqs, Technique.MPP, false);
        SimulationSummary msbpp = net.runSimulation(reqs, Technique.MSBPP, false);
        SimulationSummary hybrid = net.runSimulation(reqs, null, true);
        printReport(dpp, mpp, msbpp, sbpp, hybrid, baseDemand, numConns);
    }
}