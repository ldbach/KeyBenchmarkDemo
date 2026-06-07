package Greedy.impl;

//import java.util.List;

public class ActivitySelector {

    static class Activity {
        int id;
        int start;
        int finish;

        Activity(int id, int start, int finish) {
            this.id = id;
            this.start = start;
            this.finish = finish;
        }
    }

    /*@ public normal_behavior
      @ requires (\forall int i; 0 <= i && i < activities.length; activities[i] != null);
      @ ensures (\forall int i; 0 <= i && i < activities.length; activities[i] != null);
      @ ensures (\forall int i, j; 0 <= i && i < j && j < activities.length;
      @         activities[i].finish <= activities[j].finish);
      @ assignable activities[*];
      @*/
    private static void sortByFinishTime(Activity[] activities) {
        /*@
          @ loop_invariant 0 <= i && i <= activities.length;
          @ loop_invariant (\forall int i; 0 <= i && i < activities.length; activities[i] != null);
          @ loop_invariant (\forall int a, b; 0 <= a && a < b && b < i;
          @                activities[a].finish <= activities[b].finish);
          @ loop_invariant (\forall int a, b; 0 <= a && a < i
          @                && i <= b && b < activities.length;
          @                activities[a].finish <= activities[b].finish);
          @ assignable activities[*];
          @ decreases activities.length - i;
          @*/
        for (int i = 0; i < activities.length - 1; i++) {
            int min = i;

            /*@
              @ loop_invariant i + 1 <= j && j <= activities.length;
              @ loop_invariant 0 <= min && min < activities.length;
              @ loop_invariant activities[min] != null;
              @ loop_invariant (\forall int k; i <= k && k < j;
              @                activities[min].finish <= activities[k].finish);
              @ loop_invariant (\forall int a; 0 <= a && a < i;
              @                activities[a].finish <= activities[min].finish);
              @ assignable min;
              @ decreases activities.length - j;
              @*/
            for (int j = i + 1; j < activities.length; j++) {
                if (activities[j].finish < activities[min].finish) {
                    min = j;
                }
            }

            Activity temp = activities[i];
            activities[i] = activities[min];
            activities[min] = temp;
        }
    }

    // Helper 1: Count how many activities will be selected
    /*@ public normal_behavior
      @ requires activities.length > 0;
      @ requires (\forall int j; 0 <= j && j < activities.length; activities[j] != null);
      @ ensures \result >= 1 && \result <= activities.length;
      @*/
    private static int countSelectedActivities(Activity[] activities) {
        int count = 1;
        int tempK = 0;

        /*@
          @ loop_invariant 1 <= i && i <= activities.length;
          @ loop_invariant count >= 1 && count <= i;
          @ loop_invariant 0 <= tempK && tempK < i;
          @ loop_invariant activities.length > 0;
          @ loop_invariant (\forall int j; 0 <= j && j < activities.length; activities[j] != null);
          @ decreases activities.length - i;
          @ assignable count, tempK;
          @*/
        for (int i = 1; i < activities.length; i++) {
            if (activities[i].start >= activities[tempK].finish) {
                count++;
                tempK = i;
            }
        }
        return count;
    }

    // Helper 2: Select activities into result array
    /*@
      @ requires activities != null;
      @ requires selected != null;
      @ requires activities.length > 0;
      @ requires selected.length == activities.length;
       @ requires (\forall int i; 0 <= i && i < activities.length; activities[i] != null);
      @ requires selected.length > 0;
      @ requires \typeof(selected) == \type(Activity[]);
      @ assignable selected[*];
      @ ensures true;
      @*/
    private static void selectActivities(Activity[] activities, Activity[] selected) {
        selected[0] = activities[0];
        int k = 0; // Index of the last selected activity in activities
        int selectedIndex = 0; // Index in selected array

        /*@
          @ loop_invariant 1 <= m && m <= activities.length;
          @ loop_invariant 0 <= k && k < activities.length;
          @ loop_invariant k < m;
          @ loop_invariant 0 <= selectedIndex && selectedIndex < selected.length;
          @ loop_invariant selectedIndex <= m - 1;
          @ loop_invariant (\forall int i; 0 <= i && i < activities.length; activities[i] != null);
          @ loop_invariant activities[0] != null;
          @ loop_invariant activities[k] != null;
          @ decreases activities.length - m;
          @*/
        for (int m = 1; m < activities.length; m++) {
            if (activities[m].start >= activities[k].finish) {
                selectedIndex++;
                selected[selectedIndex] = activities[m];
                k = m;
            }
        }
    }

    /*@ public normal_behavior
      @ requires activities != null;
      @ ensures \result != null;
      @*/
    public static Activity[] greedyActivitySelector(Activity[] activities) {
        // 1. Sort activities by finish time (CLRS assumption)
        sortByFinishTime(activities);

        // 2. Handle empty case
        if (activities.length == 0) {
            return new Activity[0];
        }

        // 3. Count how many activities will be selected
        int count = countSelectedActivities(activities);

        // 4. Create result array
        Activity[] selected = new Activity[count];

        // 5. Select activities
        selectActivities(activities, selected);

        return selected;
    }

    public static void main(String[] args) {
        Activity[] activities = new Activity[8];
        activities[0] = new Activity(1, 1, 4);
        activities[1] = new Activity(2, 3, 5);
        activities[2] = new Activity(3, 0, 6);
        activities[3] = new Activity(4, 5, 7);
        activities[4] = new Activity(5, 3, 9);
        activities[5] = new Activity(6, 5, 9);
        activities[6] = new Activity(7, 6, 10);
        activities[7] = new Activity(8, 8, 11);

        Activity[] result = greedyActivitySelector(activities);

        System.out.println("Selected Activities:");
        for (int i = 0; i < result.length; i++) {
            System.out.println("Activity " + result[i].id + ": [" + result[i].start + ", " + result[i].finish + "]");
        }
    }
}
