package Sorting;

// Proved
public class InsertionSort {
    /*@ normal_behavior
      @ requires A != null;
      @ assignable A[*];
      @ ensures (\forall int j; (\forall int k; 0 <= j < k < A.length; A[j] <= A[k]));
      @ also
      @ exceptional_behavior
      @ requires A == null;
      @ signals_only NullPointerException;
      @*/
    public static void insertionSort(/*@ nullable*/int[] A) {
        // Transfer i = 2 to n (CLRS, 1-based) into i = 1 to n-1 (Java, 0-based)
        //@ loop_invariant 1 <= i && (A.length > 0 ==> i <= A.length);
        //@ loop_invariant (\forall int j; (\forall int k; 0 <= j < k < i; A[j] <= A[k]));
        //@ decreases A.length - i;
        //@ assignable A[*];
        for (int i = 1; i < A.length; i++) {
            int key = A[i];
            // Insert A[i] into the sorted sequence A[0...i-1]
            int j = i - 1;
            // Java translation: i >= 0 (because of 0-based indexing)
            //@ loop_invariant -1 <= j && j < i;
            //@ loop_invariant (\forall int k; (\forall int m; 0 <= m < k && k < j + 1; A[m] <= A[k]));
            //@ loop_invariant (\forall int k; (\forall int m; j+1 <= m < k && k <= i; A[m] <= A[k]));
            //@ loop_invariant 0 <= j < i - 1 ==> A[j] <= A[j + 1];
            //@ loop_invariant (\forall int k; j < k <= i; A[k] >= key);
            //@ decreases j + 1;
            //@ assignable A[1..j + 1];
            while (j >= 0 && A[j] > key) {
                A[j + 1] = A[j];
                j = j - 1;
            }
            A[j + 1] = key;
        }
    }

    public static void main(String[] args) {
        int[] A = {5, 2, 9, 1, 5, 6};

        // test the algorithms
        insertionSort(A);

        for (int x : A) {
            System.out.print(x + " ");
        }
    }
}
