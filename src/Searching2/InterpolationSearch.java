package Searching2;

public class InterpolationSearch {
    /*@ public normal_behavior
      @ requires arr != null;
      @ requires 0 <= lo && lo <= hi && hi < arr.length;
      @ requires arr[lo] < arr[hi];
      @ requires (\forall int i; 0 <= i && i < arr.length - 1;
      @              arr[i] <= arr[i+1]);
      @ requires arr[lo] <= x && x <= arr[hi];
      @ ensures (\result >= lo && \result <= hi)
      @       ==> arr[\result] == x;
      @ ensures \result == -1
      @       ==> (\forall int i; lo <= i && i <= hi;
      @               arr[i] != x);
      @ assignable \nothing;
      @ measured_by hi - lo;
      @*/
    public static int interpolationSearch(int arr[], int lo, int hi, int x)
    {
        int pos;

        if (lo <= hi && x >= arr[lo] && x <= arr[hi]) {

            // Probing the position with keeping
            // uniform distribution in mind.
            pos = lo
                    + (((hi - lo) / (arr[hi] - arr[lo]))
                    * (x - arr[lo]));

            // Condition of target found
            if (arr[pos] == x)
                return pos;

            // If x is larger, x is in right sub array
            if (arr[pos] < x)
                return interpolationSearch(arr, pos + 1, hi, x);

            // If x is smaller, x is in left sub array
            if (arr[pos] > x)
                return interpolationSearch(arr, lo, pos - 1, x);
        }
        return -1;
    }

    // Driver Code
    public static void main(String[] args)
    {

        // Array of items on which search will
        // be conducted.
        int arr[] = { 10, 12, 13, 16, 18, 19, 20, 21,
                22, 23, 24, 33, 35, 42, 47 };

        int n = arr.length;

        // Element to be searched
        int x = 18;
        int index = interpolationSearch(arr, 0, n - 1, x);

        // If element was found
        if (index != -1)
            System.out.println("Element found at index "
                    + index);
        else
            System.out.println("Element not found.");
    }
}
