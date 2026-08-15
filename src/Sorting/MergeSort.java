package Sorting;

// TODO: Not proved
public class MergeSort {
    private static int mergeI;
    private static int mergeJ;
    /**
     * Sorts the array using merge sort.
     *
     * Correctness argument (high level):
     * - If the subarray has size 0 or 1, it is already sorted.
     * - Otherwise, we split the array into two smaller subarrays,
     *   recursively sort them, and then merge the two sorted halves.
     */
    public static void sort(/*@ nullable*/int[] A) {
        if (A == null || A.length <= 1) {
            return;
        }
        mergeSort(A, 0, A.length - 1);
    }

    /**
     * Recursively sorts the subarray A[p..r].
     *
     * Correctness proof (by induction on r - p + 1):
     * Base case:
     *   If p >= r, the subarray has at most one element and is already sorted.
     *
     * Inductive step:
     *   Assume mergeSort correctly sorts all subarrays smaller than A[p..r].
     *   We split A[p..r] at q into two smaller subarrays:
     *     - A[p..q]
     *     - A[q+1..r]
     *   By the induction hypothesis, both recursive calls sort their subarrays.
     *   The merge step then combines two sorted subarrays into one sorted
     *   subarray A[p..r].
     *   Therefore, mergeSort correctly sorts A[p..r].
     */
    private static void mergeSort(int[] A, int p, int r) {
        if (p >= r) { // zero or one element?
            return;
        }

        int q = p + (r - p) / 2; // midpoint of A[p:r], here for the safety of overflow

        mergeSort(A, p, q); // recursively sort A[p:q]
        mergeSort(A, q + 1, r); // recursively sort A[q+1:r]
        // Merge A[p:q] and A[q+1:r] into A[p:r]
        merge(A, p, q, r);
    }

    /**
     * Merges two sorted subarrays:
     *   A[p..q] and A[q+1..r]
     * into a single sorted subarray A[p..r].
     *
     * Correctness:
     * - At each step, the smallest remaining element of the two subarrays
     *   is copied into the temporary array.
     * - When one subarray is exhausted, the remaining elements of the other
     *   subarray are copied.
     * - All elements from A[p..r] appear exactly once in sorted order.
     */
    /*@ public normal_behavior
      @ requires (\forall int x, y; p <= x && x < y && y < q - p + 1; A[x] <= A[y]);
      @ requires (\forall int x, y; q + 1 <= x && x < y && y < r - q; A[x] <= A[y]);
      @ requires 0 <= p && p <= q && q < r && r < A.length;
      @ requires (\forall int x, y; p <= x && x < y && y <= r; A[x] != A[y]);
      @ requires (\forall int x, y; p <= x && x < y && y <= q; A[x] <= A[y]);
      @ requires (\forall int x, y; q+1 <= x && x < y && y <= r; A[x] <= A[y]);
      @ ensures (\forall int x, y; p <= x && x < y && y <= r; A[x] <= A[y]);
      @ ensures (\forall int x, y; p <= x && x < y && y <= r; A[x] != A[y]);
      @ ensures (\forall int x; p <= x && x <= r;
      @     (\exists int y; p <= y && y <= r; A[x] == \old(A[y])));
      @ assignable A[p..r];
      @*/
    private static void merge(int[] A, int p, int q, int r) {
        int nL = q - p + 1;   // length of left subarray A[p:q]
        int nR = r - q;       // length of right subarray A[q+1:r]

        int[] L = new int[nL];
        int[] R = new int[nR];

        int i = 0;
        int j = 0;
        int k = p;

        // Use the verified helper to copy subarrays
        copySubArray(A, p, L, 0, nL);      // Copy A[p:q] into L[0:nL-1]
        copySubArray(A, q + 1, R, 0, nR);   // Copy A[q+1:r] into R[0:nR-1]

        i = 0;   // i indexes the smallest remaining element in L
        j = 0;   // j indexes the smallest remaining element in R
        k = p;   // k indexes the location in A to fill

        // As long as each of the arrays L and R contains an unmerged element,
        // copy the smallest unmerged element back into A[p:r].
        /*@ loop_invariant 0 <= i && i <= nL;
          @ loop_invariant 0 <= j && j <= nR;
          @ loop_invariant k == p + i + j;
          @ loop_invariant (i < nL && j < nR) ==> k < A.length;
          @ loop_invariant (\forall int x, y; p <= x < y && y < k-1; A[x] <= A[y]);
          @ loop_invariant (\forall int x; p <= x && x < k;
          @      (\exists int a; 0 <= a && a < i && A[x] == L[a]) ||
          @      (\exists int b; 0 <= b && b < j && A[x] == R[b]));
          @ loop_invariant (\forall int x, y; p <= x && x < y && y <= r; A[x] != A[y]);
          @ loop_invariant (\forall int x; k <= x && x < A.length; A[x] == \old(A[x]));
          @ loop_invariant (\forall int x; p <= x && x <= r;
          @     (\exists int y; p <= y && y <= r; A[x] == \old(A[y])));
          @ decreases (nL - i) + (nR - j);
          @ assignable A[p..A.length - 1];
          @*/
        while (i < nL && j < nR) {
            if (L[i] <= R[j]) {
                A[k] = L[i];
                i++;
            } else {
                A[k] = R[j];
                j++;
            }
            k++;
        }

        // Having gone through one of L and R entirely, copy the
        // remainder of the other to the end of A[p:r].

        // Copy remaining elements of L
        copySubArray(L, i, A, k, nL - i);

        // Copy remaining elements of R
        copySubArray(R, j, A, k + (nL - i), nR - j);
    }

    /*@ public normal_behavior
      @ requires src != dest;
      @ requires 0 <= srcStart && 0 <= destStart && 0 <= length;
      @ requires srcStart + length <= src.length;
      @ requires destStart + length <= dest.length;
      @ ensures (\forall int x; 0 <= x && x < length; dest[destStart + x] == src[srcStart + x]);
      @ assignable dest[destStart..destStart + length - 1];
      @*/
    private static void copySubArray(int[] src, int srcStart, int[] dest, int destStart, int length) {
    /*@ loop_invariant 0 <= i && i <= length;
      @ loop_invariant (\forall int x; 0 <= x && x < i; dest[destStart + x] == src[srcStart + x]);
      @ loop_invariant (\forall int x; 0 <= x && x < destStart; dest[x] == \old(dest[x]));
      @ loop_invariant (\forall int x; destStart + length <= x && x < dest.length; dest[x] == \old(dest[x]));
      @ decreases length - i;
      @ assignable dest[destStart..destStart + length - 1];
      @*/
        for (int i = 0; i < length; i++) {
            dest[destStart + i] = src[srcStart + i];
        }
    }

    /*@ public normal_behavior
      @ requires L != R && L != A && A != R;
      @ requires 0 <= p && p + L.length + R.length <= A.length;
      @ requires (\forall int x, y; 0 <= x && x < y && y < L.length; L[x] <= L[y]);
      @ requires (\forall int x, y; 0 <= x && x < y && y < R.length; R[x] <= R[y]);
      @ ensures 0 <= mergeI && mergeI <= L.length;
      @ ensures 0 <= mergeJ && mergeJ <= R.length;
      @ ensures mergeI == L.length || mergeJ == R.length;
      @ ensures (\forall int x, y; p <= x && x < y && y < p + mergeI + mergeJ; A[x] <= A[y]);
      @ ensures (\forall int x, a; p <= x && x < p + mergeI + mergeJ
      @              && mergeI <= a && a < L.length; A[x] <= L[a]);
      @ ensures (\forall int x, b; p <= x && x < p + mergeI + mergeJ
      @              && mergeJ <= b && b < R.length; A[x] <= R[b]);
      @ assignable A[p..p + L.length + R.length - 1], mergeI, mergeJ;
      @*/
    private static void mergeWhileLoop(int[] A, int p, int[] L, int[] R) {
        int i = 0;
        int j = 0;
        int k = p;

        /*@ loop_invariant 0 <= i && i <= L.length;
          @ loop_invariant 0 <= j && j <= R.length;
          @ loop_invariant k == p + i + j;
          @ loop_invariant (\forall int x, y; 0 <= x && x < y && y < L.length; L[x] <= L[y]);
          @ loop_invariant (\forall int x, y; 0 <= x && x < y && y < R.length; R[x] <= R[y]);
          @ loop_invariant (\forall int x, y; p <= x && x < y && y < k; A[x] <= A[y]);
          @ loop_invariant (\forall int x, a; p <= x && x < k && i <= a && a < L.length;
          @             A[x] <= L[a]);
          @ loop_invariant (\forall int x, b; p <= x && x < k && j <= b && b < R.length;
          @             A[x] <= R[b]);
          @ decreases (L.length - i) + (R.length - j);
          @ assignable A[p..p + L.length + R.length - 1];
          @*/
        while (i < L.length && j < R.length) {
            if (L[i] <= R[j]) {
                A[k] = L[i];
                i++;
            } else {
                A[k] = R[j];
                j++;
            }
            k++;
        }

        mergeI = i;
        mergeJ = j;
    }

    public static void main(String[] args) {
        int[] A = {5, 2, 9, 1, 5, 6};

        // Print before sorting
        System.out.print("Before sort: ");
        for (int x : A) {
            System.out.print(x + " ");
        }
        System.out.println();

        // Sort the array
        sort(A);

        // Print after sorting
        System.out.print("After sort: ");
        for (int x : A) {
            System.out.print(x + " ");
        }
        System.out.println();
    }
}
