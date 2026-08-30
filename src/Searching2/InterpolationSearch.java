package Searching2;

// found in https://dl.acm.org/doi/pdf/10.1145/3299869.3300075
// in page 2

public class InterpolationSearch {
    /**
     * @param V  Sorted array of size n
     * @param y  The target value (y*)
     * @return   Position x* of value y*, or -1 if NotFound
     */
    /*@ public normal_behavior
      @ requires V.length > 0;
      @ requires (\forall int i, j; 0 <= i && i < j && j < V.length; V[i] <= V[j]);
      @ ensures  (\result >= 0) ==> (\result < V.length && V[\result] == y);
      @ ensures  (\result == -1) ==> (\forall int i; 0 <= i && i < V.length; V[i] != y);
      @ assignable \strictly_nothing;
      @*/
    public static int interpolationSearch(int[] V, int y) {
        int left = 0;
        int right = V.length - 1;

        // Loop condition (Line 3)
        // Range check is also added to avoid searching outside valid bounds
        /*@ loop_invariant 0 <= left && right <= V.length - 1 && left - 1 <= right;
          @ loop_invariant (\forall int i; 0 <= i && i < left; V[i] != y);
          @ loop_invariant (\forall int i; right < i && i < V.length; V[i] != y);
          @ decreases right - left;
          @ assignable \strictly_nothing;
          @*/
        while (left <= right && y >= V[left] && y <= V[right]) {

            // Lines 4-6: Handle identical elements at boundary
            if (V[left] == V[right]) {
                if (V[left] == y) {
                    return left;
                }
                return -1; // NotFound
            }

            // Line 7 & 8: Slope and expected index calculation
            // Cast to long/double to prevent integer overflow during multiplication
            int expected = computeExpected(V, left, right, y);

            // Lines 9-14: Branching decisions
            if (V[expected] < y) {
                left = expected + 1;       // Line 10
            } else if (y < V[expected]) {
                right = expected - 1;      // Line 12
            } else {
                return expected;           // Line 14
            }
        }

        return -1; // Line 15: NotFound
    }

    /*@ public normal_behavior
      @ requires left >= 0 && right < V.length && left <= right;
      @ requires V[left] <= y && y <= V[right];
      @ requires V[left] < V[right];
      @ ensures left <= \result && \result <= right;
      @ assignable \strictly_nothing;
      @*/
    private static int computeExpected(int[] V, int left, int right, int y) {
        long num = (long) (right - left) * (y - V[left]);
        long den = V[right] - V[left];
        return left + (int) (num / den);
    }

    public static void main(String[] args) {
        int[] V = {10, 20, 30, 40, 50, 60, 70};
        int y = 40;

        int index = interpolationSearch(V, y);
        System.out.println("Position: " + index); // Output: 3
    }
}
