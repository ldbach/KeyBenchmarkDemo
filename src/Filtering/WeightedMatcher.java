package Filtering;

// \dl_pow concept thanks to https://research.ou.nl/ws/portalfiles/portal/41571299/Boer_M_de_IM9906_AF_SE_scriptie_PURE.pdf

public class WeightedMatcher {

    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length <= s.length;
      @ requires \dl_pow(10, 0) == 1;
      @ requires (\forall int e; e >= 0; \dl_pow(10, e + 1) == 10 * \dl_pow(10, e));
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
            //@ assert \dl_pow(10, length - i) == 10 * \dl_pow(10, length - 1 - i);
            hash = hash * 10 + s[start + i];
        }
        return hash;
    }

    /*@
      @ public normal_behavior
      @ requires n >= 0;
      @ requires \dl_pow(10, 0) == 1;
      @ requires (\forall int e; e >= 0; \dl_pow(10, e + 1) == 10 * \dl_pow(10, e));
      @ ensures \result == \dl_pow(10, n);
      @ assignable \nothing;
      @*/
    public static int power(int n) {
        int r = 1;
        /*@
          @ loop_invariant 0 <= i && i <= n;
          @ loop_invariant r == \dl_pow(10, i);
          @ assignable \nothing;
          @ decreases n - i;
          @*/
        for (int i = 0; i < n; i++) {
            //@ assert \dl_pow(10, i + 1) == 10 * \dl_pow(10, i);
            r = r * 10;
        }
        return r;
    }

    /*@
      @ public normal_behavior
      @ requires true;
      @ ensures \result == (currentHash - outgoing * pw) * 10 + incoming;
      @ assignable \nothing;
      @*/
    public static int rollHash(int currentHash, int outgoing, int incoming, int pw) {
        return (currentHash - outgoing * pw) * 10 + incoming;
    }

    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length + 1 <= s.length;
      @ requires \dl_pow(10, 0) == 1;
      @ requires (\forall int e; e >= 0; \dl_pow(10, e + 1) == 10 * \dl_pow(10, e));
      @ ensures (\sum int j; 0 <= j && j < length;
      @            s[start + 1 + j] * \dl_pow(10, length - 1 - j))
      @      == 10 * ((\sum int j; 0 <= j && j < length;
      @                  s[start + j] * \dl_pow(10, length - 1 - j))
      @               - s[start] * \dl_pow(10, length - 1))
      @         + s[start + length];
      @ assignable \nothing;
      @*/
    public static void rollLemma(int[] s, int start, int length) {
        int i = 0;
        //@ assert \dl_pow(10, length) == 10 * \dl_pow(10, length - 1);

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant
          @     (\sum int j; 0 <= j && j < i;
          @         s[start + 1 + j] * \dl_pow(10, length - 1 - j))
          @   == 10 * ((\sum int j; 0 <= j && j < i;
          @               s[start + j] * \dl_pow(10, length - 1 - j))
          @            - s[start] * \dl_pow(10, length - 1))
          @      + s[start + i] * \dl_pow(10, length - i);
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        while (i < length) {
            //@ assert \dl_pow(10, length - i) == 10 * \dl_pow(10, length - 1 - i);
            i++;
        }
    }

    /*@
      @ public normal_behavior
      @ requires text != null && pattern != null && pattern.length >= 1;
      @ requires \dl_pow(10, 0) == 1;
      @ requires (\forall int e; e >= 0; \dl_pow(10, e + 1) == 10 * \dl_pow(10, e));
      @ ensures \result == true ==>
      @   (\exists int s;
      @      0 <= s && s + pattern.length <= text.length;
      @      (\sum int j; 0 <= j && j < pattern.length;
      @         text[s + j] * \dl_pow(10, pattern.length - 1 - j))
      @      == (\sum int j; 0 <= j && j < pattern.length;
      @         pattern[j] * \dl_pow(10, pattern.length - 1 - j)));
      @ ensures pattern.length > text.length ==> \result == false;
      @ ensures \result == false ==>
      @   (\forall int s;
      @      0 <= s && s + pattern.length <= text.length;
      @      (\sum int j; 0 <= j && j < pattern.length;
      @         text[s + j] * \dl_pow(10, pattern.length - 1 - j))
      @      != (\sum int j; 0 <= j && j < pattern.length;
      @         pattern[j] * \dl_pow(10, pattern.length - 1 - j)));
      @ assignable \nothing;
      @*/
    public static boolean contains(int[] text, int[] pattern) {

        if (pattern.length > text.length) {
            return false;
        }

        int pw          = power(pattern.length - 1);
        int patternHash = computeHashWithWeights(pattern, 0, pattern.length);
        int windowHash  = computeHashWithWeights(text, 0, pattern.length);

        /*@
          @ loop_invariant 0 <= s && s <= text.length - pattern.length + 1;
          @ loop_invariant pw == \dl_pow(10, pattern.length - 1);
          @ loop_invariant patternHash
          @     == (\sum int j; 0 <= j && j < pattern.length;
          @            pattern[j] * \dl_pow(10, pattern.length - 1 - j));
          @ loop_invariant s + pattern.length <= text.length ==>
          @     windowHash == (\sum int j; 0 <= j && j < pattern.length;
          @            text[s + j] * \dl_pow(10, pattern.length - 1 - j));
          @ loop_invariant (\forall int k; 0 <= k && k < s;
          @     (\sum int j; 0 <= j && j < pattern.length;
          @         text[k + j] * \dl_pow(10, pattern.length - 1 - j))
          @     != patternHash);
          @ assignable \nothing;
          @ decreases text.length - pattern.length - s + 1;
          @*/
        for (int s = 0; s <= text.length - pattern.length; s++) {

            if (patternHash == windowHash) {
                return true;
            }

            if (s < text.length - pattern.length) {
                rollLemma(text, s, pattern.length);
                windowHash = rollHash(windowHash, text[s],
                        text[s + pattern.length], pw);
            }
        }
        return false;
    }
}