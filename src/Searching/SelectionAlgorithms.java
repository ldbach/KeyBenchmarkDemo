package Searching;

import java.util.Random;

public class SelectionAlgorithms {

    private static final Random random = new Random();

    /**
     * Finds the i-th smallest element in array A[p..r].
     * @param A The array
     * @param p Starting index
     * @param r Ending index
     * @param i The order statistic (1-based, i.e., 1 is the minimum)
     * @return The value of the i-th smallest element
     */
    public static int randomizedSelect(int[] A, int p, int r, int i) {
        // Base case: only one element in the subarray
        if (p == r) {
            return A[p];
        }

        // Partition around a random pivot
        int q = randomizedPartition(A, p, r);

        // Calculate the number of elements in the low side (including pivot)
        int k = q - p + 1;

        if (i == k) { // The pivot value is the answer
            return A[q];
        } else if (i < k) {
            // Search in the left side
            return randomizedSelect(A, p, q - 1, i);
        } else {
            // Search in the right side for the (i-k)th element
            return randomizedSelect(A, q + 1, r, i - k);
        }
    }

    private static int randomizedPartition(int[] A, int p, int r) {
        // Pick a random index between p and r
        int randomIndex = random.nextInt(r - p + 1) + p;
        swap(A, randomIndex, r);
        return partition(A, p, r);
    }

    private static int partition(int[] A, int p, int r) {
        int x = A[r]; // Pivot
        int i = p - 1;
        for (int j = p; j < r; j++) {
            if (A[j] <= x) {
                i++;
                swap(A, i, j);
            }
        }
        swap(A, i + 1, r);
        return i + 1;
    }

    private static void swap(int[] A, int i, int j) {
        int temp = A[i];
        A[i] = A[j];
        A[j] = temp;
    }

    // Driver method to test
    public static void main(String[] args) {
        int[] data = {12, 3, 5, 7, 4, 19, 26};
        int i = 3; // Find the 3rd smallest element (which is 5)

        int result = randomizedSelect(data, 0, data.length - 1, i);
        System.out.println("The " + i + "-th smallest element is: " + result);
    }
}
