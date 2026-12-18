/-
# Insertion sort

Spec in English:
  `insertionSort l` returns a list that
    1. is sorted in ascending order, and
    2. contains exactly the same elements as `l`, the same number of times
       (it is a permutation of `l`).
  Either part alone lets a wrong function through: `fun _ => []` is sorted,
  and `fun l => l` is a permutation.

In Lean:
  * sorted:      `List.Pairwise (· ≤ ·) xs`
                 (every element is ≤ every element that comes after it)
  * permutation: `List.Perm xs ys`   (from core Lean; often written `xs ~ ys`)

Why it stops: both functions are structurally recursive on the list.
Key idea: inserting into a sorted list keeps it sorted.
-/

def insertSorted (y : Int) (l : List Int) : List Int :=
  match l with
  | [] => [y]
  | x :: xs => if y ≤ x then y :: x :: xs else x :: insertSorted y xs

def insertionSort (l : List Int) : List Int :=
  match l with
  | [] => []
  | x :: xs => insertSorted x (insertionSort xs)

#eval insertionSort [7, 4, 3, 8, 1]   -- [1, 3, 4, 7, 8]

-- ===== Part 2: same elements =====

theorem insertSorted_perm : ∀ (y : Int) (l : List Int), List.Perm (insertSorted y l) (y :: l) := by
  intro y l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold insertSorted
    split
    · exact List.Perm.refl _
    · -- x :: insertSorted y xs  ~  x :: y :: xs  ~  y :: x :: xs
      exact (List.Perm.cons x ih).trans (List.Perm.swap y x xs)

theorem insertionSort_perm : ∀ (l : List Int), List.Perm (insertionSort l) l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold insertionSort
    exact (insertSorted_perm x (insertionSort xs)).trans (List.Perm.cons x ih)

-- ===== Part 1: sorted =====

theorem insertSorted_sorted : ∀ (y : Int) (l : List Int),
    List.Pairwise (· ≤ ·) l → List.Pairwise (· ≤ ·) (insertSorted y l) := by
  intro y l
  induction l with
  | nil =>
    intro _
    simp [insertSorted]
  | cons x xs ih =>
    intro h
    rw [List.pairwise_cons] at h
    unfold insertSorted
    split
    · -- y ≤ x: y goes in front, and y ≤ everything after it
      rename_i hyx
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro z hz
      rw [List.mem_cons] at hz
      cases hz with
      | inl hz => omega
      | inr hz => have := h.1 z hz; omega
    · -- x < y: x stays in front; it is ≤ y and ≤ everything in xs
      rename_i hyx
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro z hz
      rw [(insertSorted_perm y xs).mem_iff, List.mem_cons] at hz
      cases hz with
      | inl hz => omega
      | inr hz => exact h.1 z hz

theorem insertionSort_sorted : ∀ (l : List Int), List.Pairwise (· ≤ ·) (insertionSort l) := by
  intro l
  induction l with
  | nil => simp [insertionSort]
  | cons x xs ih =>
    unfold insertionSort
    exact insertSorted_sorted x (insertionSort xs) ih

-- ===== The full spec =====

theorem insertionSort_spec : ∀ (l : List Int),
    List.Pairwise (· ≤ ·) (insertionSort l) ∧ List.Perm (insertionSort l) l := by
  intro l
  exact ⟨insertionSort_sorted l, insertionSort_perm l⟩
