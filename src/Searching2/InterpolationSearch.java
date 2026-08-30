package Searching2;

// found in https://dl.acm.org/doi/pdf/10.1145/3299869.3300075
// in page 2

public class InterpolationSearch {
    /**
     * @param V  Sorted array of size n
     * @param y  The target value (y*)
     * @return   Position x* of value y*, or -1 if NotFound
     */
    public static int interpolationSearch(int[] V, int y) {
        int left = 0;
        int right = V.length - 1;

        // Loop condition (Line 3)
        // Range check is also added to avoid searching outside valid bounds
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
            long num = (long) (right - left) * (y - V[left]);
            long den = V[right] - V[left];
            int expected = left + (int) (num / den);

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

    public static void main(String[] args) {
        int[] V = {10, 20, 30, 40, 50, 60, 70};
        int y = 40;

        int index = interpolationSearch(V, y);
        System.out.println("Position: " + index); // Output: 3
    }
}
