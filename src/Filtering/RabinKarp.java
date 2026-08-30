package Filtering;

// Introduction to Algorithms page 966

public class RabinKarp {

    /*
     * Computes h = d^(m-1) mod q.
     */
    /*@
      @ public normal_behavior
      @ requires d >= 0;
      @ requires m >= 1;
      @ requires q > 1;
      @ ensures \result >= 0;
      @ ensures \result < q;
      @ assignable \nothing;
      @*/
    private static int computeHighOrderFactor(int d, int m, int q) {
        int h = 1;

        /*@
          @ loop_invariant 1 <= i && i <= m;
          @ loop_invariant h >= 0 && h < q;
          @ assignable \nothing;
          @ decreases m - i;
          @*/
        for (int i = 1; i <= m - 1; i++) {
            h = (h * d) % q;
        }

        return h;
    }

    /*
     * Computes the hash of the first m characters of s.
     * Change String s to array of integers.
     */
    /*@
      @ public normal_behavior
      @ requires (\forall int k; 0 <= k && k < s.length; s[k] >= 0);
      @ requires 1 <= m && m <= s.length;
      @ requires d >= 0;
      @ requires q > 1;
      @ ensures \result >= 0;
      @ ensures \result < q;
      @ assignable \nothing;
      @*/
    private static int computeInitialHash(int[] s, int m, int d, int q) {
        int hash = 0;

        /*@
          @ loop_invariant 0 <= i && i <= m;
          @ loop_invariant m <= s.length;
          @ loop_invariant hash >= 0 && hash < q;
          @ assignable \nothing;
          @ decreases m - i;
          @*/
        for (int i = 0; i < m; i++) {
            hash = (d * hash + s[i]) % q;
        }

        return hash;
    }

    private static int[] toIntArray(String s) {
        int[] result = new int[s.length()];

        for (int i = 0; i < s.length(); i++) {
            result[i] = s.charAt(i);
        }

        return result;
    }

    /*
     * Rabin-Karp string matching.
     *
     * Returns true if P occurs somewhere in T,
     * and false otherwise.
     */
    /*
     * Rabin-Karp string matching.
     *
     * Prints the shift whenever P occurs in T.
     */
    public static void rabinKarp(String T, String P, int d, int q) {
        int n = T.length();
        int m = P.length();

        // Pattern cannot occur if it is longer than the text
        if (m > n) {
            return;
        }

        int[] text = toIntArray(T);
        int[] pattern = toIntArray(P);

        // Compute h = d^(m-1) mod q
        int h = computeHighOrderFactor(d, m, q);

        // Hash of the pattern and first text window
        int p = computeInitialHash(pattern, m, d, q);
        int t = computeInitialHash(text, m, d, q);

        // Search all possible shifts
        for (int s = 0; s <= n - m; s++) {

            // Line 5: if p == t_s
            if (p == t) {

                // Line 6: if P[1..m] == T[s+1..s+m]
                boolean match = true;

                for (int i = 0; i < m; i++) {
                    if (pattern[i] != text[s + i]) {
                        match = false;
                        break;
                    }
                }

                if (match) {
                    // Line 7: print "Pattern occurs with shift" s
                    System.out.println("Pattern occurs with shift " + s);
                }
            }

            // Line 8: if s < n - m
            if (s < n - m) {

                // Line 9: t_{s+1} =
                // (d * (t_s - T[s+1] * h) + T[s+m+1]) mod q
                // Note: Indexing adjusted for 0-based Java arrays
                t = (d * (t - text[s] * h)
                        + text[s + m]) % q;

                // Correction for Java's remainder operator
                if (t < 0) {
                    t += q;
                }
            }
        }
    }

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
        // Example: Pattern occurs in the text
        String T1 = "2359023141526739921";
        String P1 = "31415";

        rabinKarp(T1, P1, 10, 13);
    }
}