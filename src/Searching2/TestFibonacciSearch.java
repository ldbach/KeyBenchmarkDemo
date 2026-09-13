package Searching2;

public class TestFibonacciSearch {
    // Holds the three consecutive Fibonacci numbers used during the search
    private static class Fib {
        int a, b, c;
        Fib(int a, int b, int c) { this.a = a; this.b = b; this.c = c; }
    }

    // Returns index of x if present, else returns -1
    /*@ public normal_behavior
      @ requires arr != null;
      @ requires arr.length >= 1;
      @ requires (\forall int i; 0 <= i && i < arr.length - 1;
      @             arr[i] <= arr[i + 1]);
      @ ensures \result != -1 ==>
      @         (0 <= \result && \result < arr.length && arr[\result] == x);
      @ ensures \result == -1 ==>
      @         (\forall int i; 0 <= i && i < arr.length; arr[i] != x);
      @ assignable \nothing;
      @*/
    public static int search(int[] arr, int x) {
        int n = arr.length;
        TestFibonacciSearch.Fib fib = smallestFibGreaterOrEqual(n);

        // marks the eliminated range from front
        int offset = -1;

        /*@ loop_invariant fib.c == fib.a + fib.b;
          @ loop_invariant fib.a >= 0;
          @ loop_invariant fib.b >= 0;
          @ loop_invariant fib.b >= fib.a;
          @ loop_invariant fib.c >= 1;
          @ loop_invariant fib.c > 1 ==> fib.a >= 1;
          @ loop_invariant fib.c > 1 ==> fib.b >= 1;
          @ loop_invariant fib.c > 1 ==> fib.b <= 2 * fib.a;
          @ loop_invariant offset >= -1;
          @ loop_invariant offset < n;
          @ loop_invariant (\forall int k; 0 <= k && k <= offset; arr[k] != x);
          @ loop_invariant (\forall int k; offset + fib.c < k && k < n ==> arr[k] != x);
          @ decreasing fib.c - 1;
          @ assignable fib.a, fib.b, fib.c;
          @*/
        while (fib.c > 1) {
            int i = safeIndex(offset, fib.a, n);

            if (arr[i] < x) {
                offset = i;
                //moveDown(fib);          // eliminate front part
                fib.c = fib.b;
                fib.b = fib.a;
                fib.a = fib.c - fib.b;
            } else if (arr[i] > x) {
                //moveUp(fib);            // eliminate back part
                fib.c = fib.a;
                fib.b = fib.b - fib.a;
                fib.a = fib.c - fib.b;
            } else {
                return i;               // found
            }
        }

        return checkLastElement(arr, offset, fib.b, x);
    }

    // Finds the smallest Fibonacci number >= n and returns the
    // three consecutive Fibonacci numbers (a, b, c) needed to start the search
    /*@ public normal_behavior
      @ requires n >= 1;
      @ ensures \fresh(\result);
      @ ensures \result.c >= n;
      @ ensures \result.c == \result.a + \result.b;
      @ ensures \result.a >= 0;
      @ ensures \result.b >= 1;
      @ ensures \result.b >= \result.a;
      @ assignable \nothing;
      @ ensures \result.c > 1 ==> \result.a >= 1;
      @ ensures \result.c > 1 ==> \result.b <= 2 * \result.a;
      @*/
    private static TestFibonacciSearch.Fib smallestFibGreaterOrEqual(int n) {
        int a = 0, b = 1, c = 1;
        /*@ loop_invariant c == a + b;
          @ loop_invariant a >= 0 && b >= 1;
          @ loop_invariant b >= a;
          @ decreasing (n - c >= 0 ? n - c : 0);
          @ assignable a, b, c;
          @ loop_invariant c > 1 ==> a >= 1;
          @ loop_invariant c > 1 ==> b <= 2 * a;
          @*/
        while (c < n) {
            a = b;
            b = c;
            c = a + b;
        }
        return new TestFibonacciSearch.Fib(a, b, c);
    }

    // Clamps the candidate index so it never goes out of bounds
    /*@ public normal_behavior
      @ requires n > 0;
      @ requires a >= 0;
      @ requires offset >= -1;
      @ ensures \result == (offset + a <= n - 1 ? offset + a : n - 1);
      @ ensures \result <= n - 1;
      @ ensures \result >= 0 || (offset + a < 0);
      @ assignable \strictly_nothing;
      @*/
    private static int safeIndex(int offset, int a, int n) {
        return Math.min(offset + a, n - 1);
    }

    // Eliminates the subarray from offset to i (x is bigger, search the back half)
    /*@ public normal_behavior
      @ requires fib.c == fib.a + fib.b;
      @ requires fib.a >= 1;
      @ requires fib.b >= fib.a;
      @ requires fib.b <= 2 * fib.a;
      @ ensures fib.c == \old(fib.b);
      @ ensures fib.b == \old(fib.a);
      @ ensures fib.a == \old(fib.b) - \old(fib.a);
      @ ensures fib.c == fib.a + fib.b;
      @ ensures fib.a >= 0;
      @ ensures fib.b >= 1;
      @ ensures fib.b >= fib.a;
      @ ensures fib.c < \old(fib.c);
      @ assignable fib.a, fib.b, fib.c;
      @*/
    private static void moveDown(TestFibonacciSearch.Fib fib) {
        fib.c = fib.b;
        fib.b = fib.a;
        fib.a = fib.c - fib.b;
    }

    // Eliminates the subarray after i (x is smaller, search the front half)
    /*@ public normal_behavior
      @ requires fib.c == fib.a + fib.b;
      @ requires fib.a >= 1;
      @ requires fib.b >= fib.a;
      @ requires fib.b <= 2 * fib.a;
      @ ensures fib.c == \old(fib.a);
      @ ensures fib.b == \old(fib.b) - \old(fib.a);
      @ ensures fib.a == 2 * \old(fib.a) - \old(fib.b);
      @ ensures fib.c == fib.a + fib.b;
      @ ensures fib.a >= 0;
      @ ensures fib.b >= 0;
      @ ensures fib.c < \old(fib.c);
      @ assignable fib.a, fib.b, fib.c;
      @*/
    private static void moveUp(TestFibonacciSearch.Fib fib) {
        fib.c = fib.a;
        fib.b = fib.b - fib.a;
        fib.a = fib.c - fib.b;
    }

    // Handles the final leftover single-element comparison
    /*@ public normal_behavior
      @ requires arr != null;
      @ requires offset >= -1;
      @ requires offset < arr.length;
      @ ensures (b != 0
      @      && offset + 1 < arr.length
      @      && arr[offset + 1] == x)
      @      ==> \result == offset + 1;
      @ ensures !(b != 0
      @       && offset + 1 < arr.length
      @       && arr[offset + 1] == x)
      @      ==> \result == -1;
      @ assignable \nothing;
      @*/
    private static int checkLastElement(int[] arr, int offset, int b, int x) {
        if (b != 0 && offset + 1 < arr.length && arr[offset + 1] == x) {
            return offset + 1;
        }
        return -1;
    }

    public static void main(String[] args) {
        int[] arr = {2, 3, 4, 10, 40};
        int x = 10;
        System.out.println(search(arr, x));
    }
}

