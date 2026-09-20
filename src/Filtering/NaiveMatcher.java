package Filtering;

// \dl_pow concept thanks to https://research.ou.nl/ws/portalfiles/portal/41571299/Boer_M_de_IM9906_AF_SE_scriptie_PURE.pdf

public class NaiveMatcher {

    /*@
      @ public normal_behavior
      @ requires s != null;
      @ requires 0 <= start;
      @ requires length >= 1;
      @ requires start + length <= s.length;
      @ requires (\forall int e; e >= 0;
      @            \dl_pow(10, e + 1) == 10 * \dl_pow(10, e));
      @ ensures \result == (\sum int j; 0 <= j && j < length;
      @            s[start + j] * \dl_pow(10, length - 1 - j));
      @ accessible s[*];
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ int computeHashWithWeights(int[] s, int start, int length) {
        int hash = 0;

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant hash * \dl_pow(10, length - i)
          @     == (\sum int j; 0 <= j && j < i;
          @            s[start + j] * \dl_pow(10, length - 1 - j));
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        for (int i = 0; i < length; i++) {
            hash = hash * 10 + s[start + i];
        }

        return hash;
    }

    /*@
      @ public normal_behavior
      @ requires s != null;
      @ requires 0 <= start;
      @ requires length >= 1;
      @ requires start + length <= s.length;
      @ ensures \result == (\sum int j; 0 <= j && j < length; s[start + j]);
      @ accessible s[*];
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ int simpleHash(
            int[] s, int start, int length) {

        int sum = 0;

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant sum == (\sum int j; 0 <= j && j < i; s[start + j]);
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        for (int i = 0; i < length; i++) {
            sum += s[start + i];
        }

        return sum;
    }

    /*@
      @ public normal_behavior
      @ requires text != null;
      @ requires pattern != null;
      @ requires pattern.length >= 1;

      @ ensures \result == true ==>
      @   (\exists int s;
      @      0 <= s &&
      @      s + pattern.length <= text.length &&
      @      simpleHash(text, s, pattern.length)
      @        == simpleHash(pattern, 0, pattern.length));
      @ ensures pattern.length > text.length ==> \result == false;
      @ ensures \result == false ==>
      @   (\forall int s;
      @      0 <= s &&
      @      s + pattern.length <= text.length;
      @      simpleHash(text, s, pattern.length)
      @        != simpleHash(pattern, 0, pattern.length));

      @ assignable \nothing;
      @*/
    public static boolean contains(
            int[] text, int[] pattern) {

        if (pattern.length > text.length) {
            return false;
        }

        int patternHash =
                simpleHash(pattern, 0, pattern.length);

        /*@
          @ loop_invariant 0 <= s &&
          @     s <= text.length - pattern.length + 1;
          @ loop_invariant
          @     patternHash == simpleHash(pattern, 0, pattern.length);
          @ loop_invariant (\forall int k;
          @     0 <= k && k < s;
          @     simpleHash(text, k, pattern.length) != patternHash);
          @ assignable \nothing;
          @ decreases text.length - pattern.length - s + 1;
          @*/
        for (int s = 0;
             s <= text.length - pattern.length;
             s++) {

            int windowHash =
                    simpleHash(text, s, pattern.length);

            if (patternHash == windowHash) {
                return true;
            }
        }

        return false;
    }
}