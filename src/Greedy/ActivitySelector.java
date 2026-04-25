package Greedy;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;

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

    /*@
      @ requires activities != null;
      @ ensures \result != null;
      @*/
    public static List<Activity> greedyActivitySelector(List<Activity> activities) {
        // 1. Sort activities by finish time (CLRS assumption)
        activities.sort(Comparator.comparingInt(a -> a.finish));

        List<Activity> selected = new ArrayList<>();

        if (activities.isEmpty()) return selected;

        // 2. The first activity (earliest finish) is always selected
        selected.add(activities.get(0));
        int k = 0; // Index of the last selected activity

        // 3. Iterate through the rest
        /*@
          @ loop_invariant 1 <= m && m <= activities.size();
          @ decreases activities.size() - m;
          @*/
        for (int m = 1; m < activities.size(); m++) {
            // If the start time is >= finish time of last selected activity
            if (activities.get(m).start >= activities.get(k).finish) {
                selected.add(activities.get(m));
                k = m; // Update last selected index
            }
        }

        return selected;
    }

    public static void main(String[] args) {
        List<Activity> activities = new ArrayList<>();
        activities.add(new Activity(1, 1, 4));
        activities.add(new Activity(2, 3, 5));
        activities.add(new Activity(3, 0, 6));
        activities.add(new Activity(4, 5, 7));
        activities.add(new Activity(5, 3, 9));
        activities.add(new Activity(6, 5, 9));
        activities.add(new Activity(7, 6, 10));
        activities.add(new Activity(8, 8, 11));

        List<Activity> result = greedyActivitySelector(activities);

        System.out.println("Selected Activities:");
        for (Activity a : result) {
            System.out.println("Activity " + a.id + ": [" + a.start + ", " + a.finish + "]");
        }
    }
}
