package Filtering;

public class RabinKarp {

    public static void RABIN_KARP_MATCHER(String T, String P, int d, int q) {
        int n = T.length();
        int m = P.length();

        // Compute h = d^{m-1} mod q
        int h = 1;
        for (int i = 1; i <= m - 1; i++) {
            h = (h * d) % q;
        }

        int p = 0;
        int t = 0; // Representing t_0 initially

        // Preprocessing
        // Line 1-3: Compute p and t_0
        for (int i = 0; i < m; i++) {
            p = (d * p + P.charAt(i)) % q;
            t = (d * t + T.charAt(i)) % q;
        }

        // Matching
        // Line 4: for s = 0 to n - m
        for (int s = 0; s <= n - m; s++) {
            // Line 5: if p == t_s
            if (p == t) {
                // Line 6: if P[1..m] == T[s+1..s+m]
                // Using substring for the exact 1-to-1 range check logic
                if (P.equals(T.substring(s, s + m))) {
                    // Line 7: print "Pattern occurs with shift" s
                    System.out.println("Pattern occurs with shift " + s);
                }
            }

            // Line 8: if s < n - m
            if (s < n - m) {
                // Line 9: t_{s+1} = (d * (t_s - T[s+1] * h) + T[s+m+1]) mod q
                // Note: Indexing adjusted for 0-based Java strings
                t = (d * (t - T.charAt(s) * h) + T.charAt(s + m)) % q;

                // Correction for Java's remainder operator to ensure a positive mod
                if (t < 0) {
                    t += q;
                }
            }
        }
    }

    public static void main(String[] args) {
        // Example usage
        String T = "2359023141526739921";
        String P = "31415";
        int d = 10; // Working with base-10 numbers as the book often does in examples
        int q = 13; // Prime number for the filter

        RABIN_KARP_MATCHER(T, P, d, q);
    }
}