package Filtering;

public class NaiveMatcher {

    /*@
      @ public normal_behavior
      @ requires s != null;
      @ requires 0 <= start;
      @ requires start + length <= s.length;
      @ requires length >= 1;
      @ ensures \result == s[start];
      @ assignable \nothing;
      @*/
    private static int simpleHash(
            int[] s, int start, int length) {

        return s[start];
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
          @ loop_invariant (\forall int k;
          @     0 <= k && k < s;
          @     text[k] != patternHash);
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