package Sorting;

// TODO: not proved
public class HeapSort {
    /*@ public normal_behaviour
      @ requires A != null;
      @ assignable A[*];
      @*/
    public void sort(int[] A) {
        int n = A.length;

        // Step 1: Build the heap (rearrange array)
        buildMaxHeap(A, n);

        // Step 2: One by one extract elements from heap
        int heapSize = n;
        /*@ loop_invariant
          @   0 < heapSize && heapSize <= n;
          @ decreases heapSize;
          @ assignable A[*];
          @*/
        for (int i = n - 1; i > 0; i--) {
            // Move current root to end (it's the largest)
            int temp = A[0];
            A[0] = A[i];
            A[i] = temp;

            // Reduce the heap size and fix the broken heap at the root
            heapSize--;
            maxHeapify(A, 0, heapSize);
        }
    }

    /*@ private normal_behaviour
      @ requires A != null && n == A.length;
      @ assignable A[*];
      @*/
    private void buildMaxHeap(int[] A, int n) {
        // Index of last non-leaf node is (n/2) - 1
        /*@ loop_invariant
          @   -1 <= i && i <= (n / 2) - 1;
          @ decreases i + 1;
          @ assignable A[*];
          @*/
        for (int i = (n / 2) - 1; i >= 0; i--) {
            maxHeapify(A, i, n);
        }
    }

    /*@ private normal_behaviour
      @ requires A != null;
      @ requires 0 <= i && i < heapSize && heapSize <= A.length;
      @ requires (\forall int k; 0 <= k && k < heapSize && k != i;
      @            (2*k+1 >= heapSize || A[k] >= A[2*k+1]) &&
      @            (2*k+2 >= heapSize || A[k] >= A[2*k+2]));
      @ requires 2*i+1 >= heapSize ||
      @          (A[2*i+1] <= A[i] && (2*i+2 >= heapSize || A[2*i+2] <= A[i]));
      @ ensures (\forall int k; 0 <= k && k < heapSize;
      @           (2*k+1 >= heapSize || A[k] >= A[2*k+1]) &&
      @           (2*k+2 >= heapSize || A[k] >= A[2*k+2]));
      @ measured_by heapSize - i;
      @ assignable A[*];
      @ also
      @ private normal_behaviour
      @ requires A != null;
      @ requires 0 <= i && i < heapSize && heapSize <= A.length;
      @ requires (\forall int k; 0 <= k && k < heapSize && k != i;
      @            (2*k+1 >= heapSize || A[k] >= A[2*k+1]) &&
      @            (2*k+2 >= heapSize || A[k] >= A[2*k+2]));
      @ requires 2*i+1 < heapSize && A[2*i+1] > A[i] &&
      @          (2*i+2 >= heapSize || A[2*i+1] >= A[2*i+2]);
      @ ensures (\forall int k; 0 <= k && k < heapSize;
      @           (2*k+1 >= heapSize || A[k] >= A[2*k+1]) &&
      @           (2*k+2 >= heapSize || A[k] >= A[2*k+2]));
      @ measured_by heapSize - i;
      @ assignable A[*];
      @ also
      @ private normal_behaviour
      @ requires A != null;
      @ requires 0 <= i && i < heapSize && heapSize <= A.length;
      @ requires (\forall int k; 0 <= k && k < heapSize && k != i;
      @            (2*k+1 >= heapSize || A[k] >= A[2*k+1]) &&
      @            (2*k+2 >= heapSize || A[k] >= A[2*k+2]));
      @ requires 2*i+2 < heapSize && A[2*i+2] > A[i] &&
      @          A[2*i+2] >= A[2*i+1];
      @ ensures (\forall int k; 0 <= k && k < heapSize;
      @           (2*k+1 >= heapSize || A[k] >= A[2*k+1]) &&
      @           (2*k+2 >= heapSize || A[k] >= A[2*k+2]));
      @ measured_by heapSize - i;
      @ assignable A[*];
      @*/
    private void maxHeapify(int[] A, int i, int heapSize) {
        int largest = i; // Initialize largest as root
        int l = 2 * i + 1; // Left child index
        int r = 2 * i + 2; // Right child index

        // If left child is larger than root
        if (l < heapSize && A[l] > A[largest]) {
            largest = l;
        }

        // If right child is larger than largest so far
        if (r < heapSize && A[r] > A[largest]) {
            largest = r;
        }

        // If largest is not root, swap and continue heapifying
        if (largest != i) {
            int swap = A[i];
            A[i] = A[largest];
            A[largest] = swap;

            // Recursively heapify the affected sub-tree
            maxHeapify(A, largest, heapSize);
        }
    }

    // Main method with test cases
    public static void main(String[] args) {
        HeapSort hs = new HeapSort();

        // Test Case 1
        int[] arr1 = {12, 11, 13, 5, 6, 7};
        printArray("Original 1", arr1);
        hs.sort(arr1);
        printArray("Sorted 1  ", arr1);

        // Test Case 2
        int[] arr2 = {1, 2, 3, 4, 5};
        System.out.println(); // Space between tests
        printArray("Original 2", arr2);
        hs.sort(arr2);
        printArray("Sorted 2  ", arr2);

        // Test Case 3
        int[] arr3 = {10, 9, 8, 7, 6, 5, 4};
        System.out.println();
        printArray("Original 3", arr3);
        hs.sort(arr3);
        printArray("Sorted 3  ", arr3);
    }

    // Helper method to print without using Arrays.toString()
    public static void printArray(String label, int[] A) {
        System.out.print(label + ": ");
        for (int x : A) {
            System.out.print(x + " ");
        }
        System.out.println();
    }
}
