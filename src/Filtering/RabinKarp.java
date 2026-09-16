package Filtering;

// Introduction to Algorithms page 966

// Missing same characters then the same hash value

// need accessible nothing

public class RabinKarp {

    /*
     * Computes h = d^(m-1) mod q.
     * Here computes the weight of the leading digit in an m-digit base-d number.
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
     * Uses method: hash = (...((s[0]*d + s[1])*d + s[2])*d + ...) mod q.
     * Change String s to array of integers.
     *
     * Used to compute both the pattern's hash (fixed for the whole run)
     * and the text's initial window hash (later updated in O(1) per
     * shift by rollHash, rather than recomputed from scratch).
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

    /*
     * Checks whether pattern[0..pattern.length-1] equals
     * text[s..s+pattern.length-1].
     */
    /*@
      @ public normal_behavior
      @ requires 0 <= s;
      @ requires s + pattern.length <= text.length;
      @ ensures \result <==> (\forall int i;
      @            0 <= i && i < pattern.length;
      @            pattern[i] == text[s + i]);
      @ assignable \nothing;
      @*/
    private static boolean matchesAt(int[] text, int[] pattern, int s) {
        /*@
          @ loop_invariant 0 <= i && i <= pattern.length;
          @ loop_invariant (\forall int k;
          @        0 <= k && k < i;
          @        pattern[k] == text[s + k]);
          @ assignable \nothing;
          @ decreases pattern.length - i;
          @*/
        for (int i = 0; i < pattern.length; i++) {
            if (pattern[i] != text[s + i]) {
                return false;
            }
        }
        return true;
    }

    /*
     * Computes t_{s+1} from t_s (line 9 of RABIN_KARP_MATCHER),
     * including the correction needed for Java's % operator.
     *
     * Rolls the hash forward in O(1) instead of recomputing from
     * scratch: drop the outgoing digit (weight h = d^(m-1)),
     * shift the rest up one place (x d), add the incoming digit.
     *
     * newT = d * (t - outgoing * h) + incoming   (mod q) with
     * h is the weight of the leading digit.
     * t is the current window hash.
     * outgoing is the digit leaving.
     * incoming is the digit coming.
     *
     * The case newT < 0 corrects Java's % operator.
     */
    /*@
      @ public normal_behavior
      @ requires d >= 0;
      @ requires q > 1;
      @ requires 0 <= t && t < q;
      @ requires outgoing >= 0;
      @ requires incoming >= 0;
      @ ensures \result >= 0;
      @ ensures \result < q;
      @ assignable \nothing;
      @*/
    private static int rollHash(int t, int d, int h, int outgoing, int incoming, int q) {
        int newT = (d * (t - outgoing * h) + incoming) % q;

        if (newT < 0) {
            newT += q;
        }

        return newT;
    }

    /*
     * Finds where `pattern` appears inside `text`, using hash values
     * instead of comparing letters everywhere.
     *
     * Idea: give the pattern a hash value. Slide a same-size
     * window across the text, giving each window a hash value too.
     * Only when a window's hash value matches the pattern's do we
     * bother comparing actual letters (to rule out a lucky coincidence).
     * This way we skip letter-by-letter checks almost everywhere.
     */
    /*@
      @ public normal_behavior
      @ requires text != null;
      @ requires (\forall int k; 0 <= k && k < text.length; text[k] >= 0);
      @ requires pattern != null;
      @ requires pattern.length >= 1;
      @ requires (\forall int k; 0 <= k && k < pattern.length; pattern[k] >= 0);
      @ requires d >= 0;
      @ requires q > 1;
      @ ensures \result == -1 || \result <= text.length - pattern.length;
      @ ensures \result != -1 ==>
      @     (\forall int i; 0 <= i && i < pattern.length; pattern[i] == text[\result + i]);
      @ ensures \result == -1 ==>
      @     (\forall int s; 0 <= s && s <= text.length - pattern.length;
      @         !(\forall int i; 0 <= i && i < pattern.length; pattern[i] == text[s + i]));
      @ assignable \nothing;
      @*/
    private static int rabinKarpCore(int[] text, int[] pattern, int d, int q) {
        int n = text.length;
        int m = pattern.length;

        if (m > n) {
            return -1;
        }

        int h = computeHighOrderFactor(d, m, q); // weight used to roll the hash
        int p = computeInitialHash(pattern, m, d, q); // pattern's hash value (fixed)
        int t = computeInitialHash(text, m, d, q); // hash value of the first window

        // Slide the window one position at a time across the text.
        /*@
          @ loop_invariant 0 <= s && s <= n - m + 1;
          @ loop_invariant t >= 0 && t < q;
          @ loop_invariant (\forall int k; 0 <= k && k < s;
          @     !(\forall int i; 0 <= i && i < m; pattern[i] == text[k + i]));
          @ assignable \nothing;
          @ decreases n - m - s + 1;
          @*/
        for (int s = 0; s <= n - m; s++) {
            // hash value match -> double-check letter by letter,
            // in case two different chunks happen to share the same hash value.
            if (p == t && matchesAt(text, pattern, s)) {
                return s;
            }
            // Move to the next window: update the hash value cheaply
            // instead of recomputing it from scratch.
            if (s < n - m) {
                t = rollHash(t, d, h, text[s], text[s + m], q);
            }
        }

        return -1;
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
     * Returns the shift of the first occurrence of P in T,
     * or -1 if P does not occur in T.
     */
    public static int rabinKarp(String T, String P, int d, int q) {
        int[] text = toIntArray(T);
        int[] pattern = toIntArray(P);
        return rabinKarpCore(text, pattern, d, q);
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

        int shift = rabinKarp(T1, P1, 10, 13);

        if (shift != -1) {
            System.out.println("Pattern occurs with shift " + shift);
        } else {
            System.out.println("Pattern does not occur in text");
        }
    }
}