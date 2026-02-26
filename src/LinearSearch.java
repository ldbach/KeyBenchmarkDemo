import java.io.*;

class LinearSearch {
    /*@
      @ public normal_behavior
      @   requires arr != null;
      @   requires N >= 0 && N <= arr.length;
      @   assignable \nothing;
      @   ensures (\exists int i; 0 <= i && i < N; arr[i] == x)
      @            ==> \result >= 0 && \result < N && arr[\result] == x;
      @   ensures !(\exists int i; 0 <= i && i < N; arr[i] == x)
      @            ==> \result == -1;
      @ also
      @ public exceptional_behavior
      @   requires arr == null;
      @   assignable \nothing;
      @   signals_only NullPointerException;
      @*/
    public static int search(/*@ nullable @*/ int arr[], int N, int x)
    {
       if (arr == null) {
            throw new NullPointerException();
        }
        /*@
          @ maintaining 0 <= i && i <= N;
          @ maintaining (\forall int j; 0 <= j && j < i ==> arr[j] != x);
          @ decreasing N - i;
          @ assignable \nothing;
        @*/
        for (int i = 0; i < N; i++) {
            if (arr[i] == x)
                return i;
        }
        return -1;
    }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public int searchTest() {
        return search(null, 0, 7);
    }

    public static void main(String args[])
    {
        int arr[] = { 2, 3, 4, 10, 40 };
        int x = 10;

        int result = search(arr, arr.length, x);
        if (result == -1)
            System.out.print(
                    "Element is not present in array");
        else
            System.out.print("Element is present at index "
                    + result);
    }
}
