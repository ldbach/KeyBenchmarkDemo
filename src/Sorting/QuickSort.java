package Sorting;

// TODO: Not proved
public class QuickSort {
    public static void main(String[] args) {
        // Test Case 1: Standard unsorted array
        int[] arr1 = {2, 8, 7, 1, 3, 5, 6, 4};
        runTest("Standard Case", arr1);

        // Test Case 2: Already sorted array
        int[] arr2 = {1, 2, 3, 4, 5};
        runTest("Already Sorted", arr2);

        // Test Case 3: Reverse sorted array
        int[] arr3 = {10, 7, 5, 3, 1};
        runTest("Reverse Sorted", arr3);

        // Test Case 4: Array with duplicates
        int[] arr4 = {3, 5, 3, 1, 2, 3};
        runTest("Duplicates", arr4);
    }

    /*@ public normal_behavior
      @ requires A != null;
      @ requires 0 <= p && p <= r + 1 && r < A.length;
      @ requires (\forall int i, j; 0 <= i && i < j && j < A.length ==> A[i] != A[j]);
      @ ensures (\forall int i, j; 0 <= i && i < j && j < A.length ==> A[i] != A[j]);
      @ ensures (\forall int n; p <= n && n <= r
      @         ==> (\exists int m; p <= m && m <= r && A[n] == \old(A[m])));
      @ ensures (\forall int i, j; p <= i && i < j && j <= r ==> A[i] <= A[j]);
      @ assignable A[p..r];
      @ measured_by (p <= r ? r - p : 0);
      @*/
    public static void quickSort(int[] A, int p, int r) {
        if (p < r) {
            // q is the partitioning index, A[q] is now at right place
            int q = partition(A, p, r);
            quickSort(A, p, q - 1);  // Before q
            quickSort(A, q + 1, r);  // After q
        }
    }

    /*@ private normal_behavior
      @ requires A != null;
      @ requires 0 <= p && p <= r && r < A.length;
      @ requires (\forall int i, j; 0 <= i && i < j && j < A.length ==> A[i] != A[j]);
      @ ensures p <= \result && \result <= r;
      @ ensures (\forall int k; p <= k && k < \result; A[k] <= A[\result]);
      @ ensures A[\result] == \old(A[r]);
      @ ensures (\forall int k; \result < k && k <= r; A[k] > A[\result]);
      @ ensures (\forall int i, j; 0 <= i && i < j && j < A.length ==> A[i] != A[j]);
      @ ensures (\forall int i, j; p <= i && i < \result && \result < j && j <= r ==> A[i] <= A[j]);
      @ ensures (\forall int n; p <= n && n <= r
      @         ==> (\exists int m; p <= m && m <= r && A[n] == \old(A[m])));
      @ assignable A[p..r];
      @*/
    /* Step 1: Run Full Auto Pilot at the beginning.
       Step 2: Try Close Provable Goals Below.
       Step 3: If goals are not closed, then try Update Simplication Only then do step 2 again.
       Step 4: If goals are not closed, then try Update Simplication Only and SMT Preparation,
               then run z3 and apply it to close some open goals, do step 2 again.
       */
    private static int partition(int[] A, int p, int r) {
        int x = A[r];          // The pivot
        int i = p - 1;         // Index of smaller element

        /*@ loop_invariant p - 1 <= i && i < j && j <= r;
          @ loop_invariant (\forall int k; p <= k && k <= i; A[k] <= x);
          @ loop_invariant A[r] == x;
          @ loop_invariant (\forall int k; i+1 <= k && k < j; A[k] > x);
          @ loop_invariant (\forall int a, b; 0 <= a && a < b && b < A.length ==> A[a] != A[b]);
          @ loop_invariant (\forall int n; p <= n && n <= r
          @         ==> (\exists int m; p <= m && m <= r && A[n] == \old(A[m])));
          @ assignable A[p..r];
          @ decreasing r - j;
          @*/
        for (int j = p; j <= r - 1; j++) {
            // If current element is smaller than or equal to pivot
            if (A[j] <= x) {
                i++;
                // Swap A[i] with A[j]
                int temp = A[i];
                A[i] = A[j];
                A[j] = temp;
            }
        }
        // Swap A[i+1] with A[r] (the pivot)
        int temp = A[i + 1];
        A[i + 1] = A[r];
        A[r] = temp;

        return i + 1;
    }

    // Helper method to print and run tests
    private static void runTest(String label, int[] arr) {
        System.out.println("--- " + label + " ---");
        System.out.print("Before: ");
        printArray(arr);

        quickSort(arr, 0, arr.length - 1);

        System.out.print("After:  ");
        printArray(arr);
        System.out.println();
    }

    private static void printArray(int[] arr) {
        for (int i : arr) System.out.print(i + " ");
        System.out.println();
    }
}
