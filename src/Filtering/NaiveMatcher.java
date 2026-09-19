package Filtering;

public class NaiveMatcher {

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