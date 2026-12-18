/-
# Quicksort

Spec in English:
  `quickSort l` returns a list that
    1. is sorted in ascending order, and
    2. is a permutation of `l` (same elements, same number of times).

Algorithm: take the first element as the pivot `p`; split the rest into
  the elements smaller than `p` and the elements not smaller than `p`;
  sort both parts; put them back together as  smaller ++ [p] ++ notSmaller.

Measure (why it stops): the length of the list. Each part is a filtered
  version of the tail, so it is no longer than the tail, which is shorter
  than the list.

Key idea (partition): everything in the left part is < p ≤ everything in
  the right part. So if both parts are sorted, the whole result is sorted.

Note: `smaller` and `notSmaller` are named helper functions rather than
  inline `filter` calls, so that Lean's termination check and
  `fun_induction` see simple arguments.
-/

def smaller (p : Int) (xs : List Int) : List Int := xs.filter (fun x => decide (x < p))
def notSmaller (p : Int) (xs : List Int) : List Int := xs.filter (fun x => !decide (x < p))

theorem smaller_length (p : Int) (xs : List Int) : (smaller p xs).length ≤ xs.length :=
  List.length_filter_le _ _
theorem notSmaller_length (p : Int) (xs : List Int) : (notSmaller p xs).length ≤ xs.length :=
  List.length_filter_le _ _

def quickSort : List Int → List Int
  | [] => []
  | p :: xs => quickSort (smaller p xs) ++ [p] ++ quickSort (notSmaller p xs)
termination_by l => l.length
decreasing_by
  · have := smaller_length p xs
    simp only [List.length_cons]; omega
  · have := notSmaller_length p xs
    simp only [List.length_cons]; omega

#eval quickSort [5, 2, 9, 1, 5, 6, -3]   -- [-3, 1, 2, 5, 5, 6, 9]

theorem quickSort_perm : ∀ (l : List Int), List.Perm (quickSort l) l := by
  intro l
  fun_induction quickSort l with
  | case1 => exact List.Perm.refl _
  | case2 p xs ih1 ih2 =>
    have hsplit : List.Perm (smaller p xs ++ notSmaller p xs) xs :=
      List.filter_append_perm (fun x => decide (x < p)) xs
    have h1 := List.Perm.append (List.Perm.append ih1 (List.Perm.refl [p])) ih2
    refine h1.trans ?_
    rw [List.append_assoc, List.singleton_append]
    exact List.perm_middle.trans (List.Perm.cons p hsplit)

theorem quickSort_sorted : ∀ (l : List Int), List.Pairwise (· ≤ ·) (quickSort l) := by
  intro l
  fun_induction quickSort l with
  | case1 => simp
  | case2 p xs ih1 ih2 =>
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨ih1, by simp, ?_⟩, ih2, ?_⟩
    · intro a ha b hb
      rw [(quickSort_perm _).mem_iff, smaller, List.mem_filter] at ha
      simp at hb ha
      omega
    · intro a ha b hb
      rw [(quickSort_perm _).mem_iff, notSmaller, List.mem_filter] at hb
      simp at hb
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · rw [(quickSort_perm _).mem_iff, smaller, List.mem_filter] at ha
        simp at ha
        omega
      · simp at ha
        omega

theorem quickSort_spec : ∀ (l : List Int),
    List.Pairwise (· ≤ ·) (quickSort l) ∧ List.Perm (quickSort l) l := by
  intro l
  exact ⟨quickSort_sorted l, quickSort_perm l⟩
