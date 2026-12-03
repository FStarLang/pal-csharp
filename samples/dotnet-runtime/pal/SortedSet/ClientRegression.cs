using PalLang;

namespace System.Collections.Generic
{
    internal static class SortedSetClientRegression
    {
        [System.Diagnostics.Conditional("PAL"), SpecOp("Pulse.Lib.CSharp.Sorted.lower_bound_prefix")]
        internal static void Locate<T>(IComparer<T> comparer, Seq<T> items, T item, SpecInt position) { }

        [Ensures("Result.SpecComparer == Comparer<int>.Default")]
        [Ensures("Result.SpecItems.Length == 3 && Result.SpecItems[0] == 1 && Result.SpecItems[1] == 2 && Result.SpecItems[2] == 3")]
        internal static SortedSet<int> CreateThree()
        {
            var set = new SortedSet<int>();
            Pal.Assert(set.SpecItems.Length == 0);
            bool missing = set.Remove(42);
            Pal.Assert(!missing && set.SpecItems.Length == 0);

            bool addedThree = set.Add(3);
            Pal.Assert(addedThree && set.SpecItems.Length == 1 && set.SpecItems[0] == 3);
            bool addedOne = set.Add(1);
            Pal.Assert(addedOne && set.SpecItems.Length == 2 &&
                set.SpecItems[0] == 1 && set.SpecItems[1] == 3);
            bool addedTwo = set.Add(2);
            Pal.Assert(addedTwo && set.SpecItems.Length == 3 &&
                set.SpecItems[0] == 1 && set.SpecItems[1] == 2 && set.SpecItems[2] == 3);
            return set;
        }

        [Requires("set.SpecComparer == Comparer<int>.Default")]
        [Requires("set.SpecItems.Length == 3 && set.SpecItems[0] == 1 && set.SpecItems[1] == 2 && set.SpecItems[2] == 3")]
        [Ensures("Result && set.SpecComparer == Comparer<int>.Default")]
        [Ensures("set.SpecItems.Length == 2 && set.SpecItems[0] == 1 && set.SpecItems[1] == 3")]
        internal static bool RemoveMiddle(SortedSet<int> set)
        {
            Locate(set.SpecComparer, set.SpecItems, 2, 1);
            bool duplicate = set.Add(2);
            Pal.Assert(!duplicate && set.SpecItems.Length == 3 &&
                set.SpecItems[0] == 1 && set.SpecItems[1] == 2 && set.SpecItems[2] == 3);
            Locate(set.SpecComparer, set.SpecItems, 42, 3);
            bool missing = set.Remove(42);
            Pal.Assert(!missing && set.SpecItems.Length == 3 &&
                set.SpecItems[0] == 1 && set.SpecItems[1] == 2 && set.SpecItems[2] == 3);
            Locate(set.SpecComparer, set.SpecItems, 2, 1);
            bool removed = set.Remove(2);
            Pal.Assert(removed && set.SpecItems.Length == 2 &&
                set.SpecItems[0] == 1 && set.SpecItems[1] == 3);
            bool observed = ObserveOuterPair(set);
            return !duplicate && !missing && removed && observed;
        }

        [Requires("set.SpecComparer == Comparer<int>.Default")]
        [Requires("set.SpecItems.Length == 2 && set.SpecItems[0] == 1 && set.SpecItems[1] == 3")]
        [Ensures("Result")]
        [Frac("p")]
        internal static bool ObserveOuterPair(SortedSet<int> set)
        {
            int count = set.Count;
            Pal.Assert(count == 2);
            bool one = set.Contains(1);
            Pal.Assert(one);
            bool two = set.Contains(2);
            Pal.Assert(!two);
            Locate(set.SpecComparer, set.SpecItems, 3, 1);
            bool three = set.Contains(3);
            Pal.Assert(three);
            return count == 2 && one && !two && three;
        }

        [Ensures("Result")]
        internal static bool RoundTrip()
        {
            var set = CreateThree();
            bool updated = RemoveMiddle(set);
            Pal.Assert(set.SpecItems.Length == 2 &&
                set.SpecItems[0] == 1 && set.SpecItems[1] == 3);

            Locate(set.SpecComparer, set.SpecItems, 2, 1);
            bool reinserted = set.Add(2);
            Pal.Assert(reinserted && set.SpecItems.Length == 3 &&
                set.SpecItems[0] == 1 && set.SpecItems[1] == 2 && set.SpecItems[2] == 3);
            Locate(set.SpecComparer, set.SpecItems, 1, 0);
            bool removedOne = set.Remove(1);
            Pal.Assert(removedOne && set.SpecItems.Length == 2 &&
                set.SpecItems[0] == 2 && set.SpecItems[1] == 3);
            Locate(set.SpecComparer, set.SpecItems, 2, 0);
            bool removedTwo = set.Remove(2);
            Pal.Assert(removedTwo && set.SpecItems.Length == 1 && set.SpecItems[0] == 3);
            Locate(set.SpecComparer, set.SpecItems, 3, 0);
            bool removedThree = set.Remove(3);
            Pal.Assert(removedThree && set.SpecItems.Length == 0);
            bool missing = set.Remove(3);
            Pal.Assert(!missing && set.SpecItems.Length == 0);
            int count = set.Count;
            Pal.Assert(count == 0);
            bool present = set.Contains(3);
            Pal.Assert(!present);
            return updated && reinserted && removedOne && removedTwo && removedThree &&
                !missing && count == 0 && !present;
        }
    }
}
