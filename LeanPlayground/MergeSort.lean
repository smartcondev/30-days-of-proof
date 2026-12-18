/-
# Merge sort

Spec in English:
  `mergeSort l` returns a list that
    1. is sorted in ascending order, and
    2. is a permutation of `l` (same elements, same number of times).

Measure (why it stops): the length of the list. Each half is strictly
  shorter than the list when the list has at least 2 elements.
  (`merge` stops because one of its two lists gets shorter at every call.)

Key ideas:
  * `merge` of two sorted lists is sorted (`merge_sorted`), and contains
    exactly the elements of both (`merge_perm`).
  * The two halves `take` and `drop` together give back the whole list
    (`List.take_append_drop`), so sorting each half and merging keeps
    every element.
-/

def merge : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys

def mergeSort (l : List Int) : List Int :=
  if h : l.length < 2 then l
  else
    merge (mergeSort (l.take (l.length / 2))) (mergeSort (l.drop (l.length / 2)))
termination_by l.length
decreasing_by
  all_goals simp [List.length_take, List.length_drop]; omega

#eval mergeSort [5, 2, 9, 1, 5, 6, -3]   -- [-3, 1, 2, 5, 5, 6, 9]

theorem merge_perm : ∀ (xs ys : List Int), List.Perm (merge xs ys) (xs ++ ys) := by
  intro xs ys
  fun_induction merge xs ys with
  | case1 ys => exact List.Perm.refl _
  | case2 xs h => simp
  | case3 x xs y ys hxy ih => exact List.Perm.cons x ih
  | case4 x xs y ys hxy ih =>
    -- y :: merge (x::xs) ys ~ y :: (x::xs ++ ys) ~ x::xs ++ y::ys
    exact (List.Perm.cons y ih).trans (List.perm_middle).symm

theorem merge_sorted : ∀ (xs ys : List Int), List.Pairwise (· ≤ ·) xs → List.Pairwise (· ≤ ·) ys →
    List.Pairwise (· ≤ ·) (merge xs ys) := by
  intro xs ys
  fun_induction merge xs ys with
  | case1 ys => intro _ h; exact h
  | case2 xs h => intro h _; exact h
  | case3 x xs y ys hxy ih =>
    intro hx hy
    rw [List.pairwise_cons] at hx
    rw [List.pairwise_cons]
    refine ⟨?_, ih hx.2 hy⟩
    intro z hz
    rw [(merge_perm xs (y :: ys)).mem_iff, List.mem_append] at hz
    rw [List.pairwise_cons] at hy
    rcases hz with hz | hz
    · exact hx.1 z hz
    · rw [List.mem_cons] at hz
      rcases hz with hz | hz
      · omega
      · have := hy.1 z hz; omega
  | case4 x xs y ys hxy ih =>
    intro hx hy
    rw [List.pairwise_cons] at hy
    rw [List.pairwise_cons]
    refine ⟨?_, ih hx hy.2⟩
    intro z hz
    rw [(merge_perm (x :: xs) ys).mem_iff, List.mem_append] at hz
    rw [List.pairwise_cons] at hx
    rcases hz with hz | hz
    · rw [List.mem_cons] at hz
      rcases hz with hz | hz
      · omega
      · have := hx.1 z hz; omega
    · exact hy.1 z hz

theorem mergeSort_perm : ∀ (l : List Int), List.Perm (mergeSort l) l := by
  intro l
  fun_induction mergeSort l with
  | case1 l h => exact List.Perm.refl _
  | case2 l h ih1 ih2 =>
    refine (merge_perm _ _).trans ?_
    have := List.Perm.append ih1 ih2
    rw [List.take_append_drop] at this
    exact this

theorem mergeSort_sorted : ∀ (l : List Int), List.Pairwise (· ≤ ·) (mergeSort l) := by
  intro l
  fun_induction mergeSort l with
  | case1 l h =>
    match l, h with
    | [], _ => simp
    | [_], _ => simp
  | case2 l h ih1 ih2 => exact merge_sorted _ _ ih1 ih2

theorem mergeSort_spec : ∀ (l : List Int),
    List.Pairwise (· ≤ ·) (mergeSort l) ∧ List.Perm (mergeSort l) l := by
  intro l
  exact ⟨mergeSort_sorted l, mergeSort_perm l⟩
