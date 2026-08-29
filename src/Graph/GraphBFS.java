package Graph;

import java.util.*;

// Algorithm in page 556 from the book Thomas H. Cormen et al. Introduction to Algorithms. 4th ed.
public class GraphBFS {

    public enum Color {
        WHITE, GRAY, BLACK
    }

    public static class Vertex {
        char label;
        Color color;
        int d;
        Vertex pi;

        public Vertex(char label) {
            this.label = label;
            this.color = Color.WHITE;
            this.d = Integer.MAX_VALUE;
            this.pi = null;
        }
    }

    public static class Graph {
        List<Vertex> V;
        Map<Vertex, List<Vertex>> Adj;

        public Graph() {
            V = new ArrayList<>();
            Adj = new HashMap<>();
        }

        public void addVertex(Vertex u) {
            V.add(u);
            Adj.put(u, new ArrayList<>());
        }

        public void addEdge(Vertex u, Vertex v) {
            Adj.get(u).add(v);
        }
    }

    // BFS(G, s)
    public static void bfs(Graph G, Vertex s) {
        // for each vertex u ∈ G.V - {s}
        for (Vertex u : G.V) {
            if (u != s) {
                // u.color = WHITE
                u.color = Color.WHITE;
                // u.d = ∞
                u.d = Integer.MAX_VALUE;
                // u.pi = NIL
                u.pi = null;
            }
        }

        // s.color = GRAY
        s.color = Color.GRAY;
        // s.d = 0
        s.d = 0;
        // s.pi = NIL
        s.pi = null;

        // Q = ∅
        Queue<Vertex> Q = new LinkedList<>();
        // ENQUEUE(Q, s)
        Q.add(s);

        // while Q ≠ ∅
        while (!Q.isEmpty()) {
            // u = DEQUEUE(Q)
            Vertex u = Q.poll();

            // for each v ∈ G.Adj[u]
            // search the neighbors of u
            for (Vertex v : G.Adj.get(u)) {
                // if v.color == WHITE
                // is v being discovered now?
                if (v.color == Color.WHITE) {
                    // v.color = GRAY
                    v.color = Color.GRAY;
                    // v.d = u.d + 1
                    v.d = u.d + 1;
                    // v.pi = u
                    v.pi = u;
                    // ENQUEUE(Q, v)
                    // v is now on the frontier
                    Q.add(v);
                }
            }
            // u.color = BLACK
            // u is now behind the frontier
            u.color = Color.BLACK;
        }
    }

    public static void printPath(Vertex s, Vertex v) {
        if (v == s) {
            System.out.print(s.label);
        } else if (v.pi == null) {
            System.out.print("No path");
        } else {
            printPath(s, v.pi);
            System.out.print(" -> " + v.label);
        }
    }

    public static void main(String[] args) {
        Graph graph = new Graph();

        Vertex s = new Vertex('s');
        Vertex w = new Vertex('w');
        Vertex r = new Vertex('r');
        Vertex x = new Vertex('x');
        Vertex v = new Vertex('v');

        graph.addVertex(s);
        graph.addVertex(w);
        graph.addVertex(r);
        graph.addVertex(x);
        graph.addVertex(v);

        graph.addEdge(s, w);
        graph.addEdge(s, r);
        graph.addEdge(w, x);
        graph.addEdge(r, v);
        graph.addEdge(x, v);

        bfs(graph, s);

        for (Vertex target : graph.V) {
            System.out.print("Path to " + target.label + ": ");
            printPath(s, target);
            System.out.println(" (Dist: " + (target.d == Integer.MAX_VALUE ? "∞" : target.d) + ")");
        }
    }
}
