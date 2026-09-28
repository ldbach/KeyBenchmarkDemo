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
    public static /*@ pure @*/ int simpleHash(int[] s, int start, int length) {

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
      @ requires true;
      @ ensures \result == currentHash - outgoing + incoming;
      @ assignable \nothing;
      @*/
    public static int rollHash(int currentHash, int outgoing, int incoming) {
        return currentHash - outgoing + incoming;
    }

    /*@
      @ public normal_behavior
      @ requires s != null;
      @ requires 0 <= start;
      @ requires length >= 1;
      @ requires start + length + 1 <= s.length;
      @ ensures (\sum int j; 0 <= j && j < length; s[start + 1 + j])
      @      == (\sum int j; 0 <= j && j < length; s[start + j])
      @         - s[start] + s[start + length];
      @ assignable \nothing;
      @*/
    public static void rollLemma(int[] s, int start, int length) {
        int i = 0;

    /*@
      @ loop_invariant 0 <= i && i <= length;
      @ loop_invariant (\sum int j; 0 <= j && j < i; s[start + 1 + j])
      @             == (\sum int j; 0 <= j && j < i; s[start + j])
      @                - s[start] + s[start + i];
      @ assignable \nothing;
      @ decreases length - i;
      @*/
        while (i < length) {
            i++;
        }
    }

    /*@
      @ public normal_behavior
      @ requires text != null;
      @ requires pattern != null;
      @ requires pattern.length >= 1;
      @ ensures \result == true ==>
      @   (\exists int s;
      @      0 <= s && s + pattern.length <= text.length;
      @      (\sum int j; 0 <= j && j < pattern.length; text[s + j])
      @        == (\sum int j; 0 <= j && j < pattern.length; pattern[j]));
      @ ensures pattern.length > text.length ==> \result == false;
      @ ensures \result == false ==>
      @   (\forall int s;
      @      0 <= s && s + pattern.length <= text.length;
      @      (\sum int j; 0 <= j && j < pattern.length; text[s + j])
      @        != (\sum int j; 0 <= j && j < pattern.length; pattern[j]));
      @ assignable \nothing;
      @*/
    public static boolean contains(int[] text, int[] pattern) {

        if (pattern.length > text.length) {
            return false;
        }

        int patternHash = simpleHash(pattern, 0, pattern.length);
        int windowHash  = simpleHash(text, 0, pattern.length);

        /*@
          @ loop_invariant 0 <= s && s <= text.length - pattern.length + 1;
          @ loop_invariant patternHash
          @     == (\sum int j; 0 <= j && j < pattern.length; pattern[j]);
          @ loop_invariant s + pattern.length <= text.length ==>
          @     windowHash
          @       == (\sum int j; 0 <= j && j < pattern.length; text[s + j]);
          @ loop_invariant (\forall int k; 0 <= k && k < s;
          @     (\sum int j; 0 <= j && j < pattern.length; text[k + j])
          @       != patternHash);
          @ assignable \nothing;
          @ decreases text.length - pattern.length - s + 1;
          @*/
        for (int s = 0; s <= text.length - pattern.length; s++) {

            if (patternHash == windowHash) {
                return true;
            }

            if (s < text.length - pattern.length) {
                rollLemma(text, s, pattern.length);
                windowHash = rollHash(windowHash, text[s], text[s + pattern.length]);
            }
        }

        return false;
    }
}