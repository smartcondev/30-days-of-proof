import LeanPlayground.Heapify

/-
# Heap sort

Spec in English:
  `heapSort a` returns an array that
    1. is sorted in ascending order (`SortedArr`), and
    2. is a permutation of `a` (`Array.Perm`).

Algorithm:
  1. Build a max-heap bottom-up: sift down at every position, from the
     last to the first (`buildHeap`).
  2. Repeat while the heap has more than one element: swap the root (the
     largest value) with the last element of the heap, shrink the heap by
     one, and sift the new root down (`sortGo`).

Measures (why it stops): `buildGo` counts its position down to 0
  (structural recursion); `sortGo` shrinks the heap size `e`.

Invariants:
  * build phase (`buildGo_heap`): every node from position `i` on is fine.
  * sort phase (`SortInv a e`): the first `e` positions form a heap, the
    rest is sorted, and every value in the heap part is ≤ every value in
    the sorted part. When `e` reaches 1, the whole array is sorted.
-/

-- ===== build heap =====

def buildGo (a : Array Int) (n : Nat) (hn : n ≤ a.size) : Nat → Array Int
  | 0 => a
  | i + 1 => buildGo (siftDown a n i hn) n (by rw [siftDown_size]; exact hn) i

theorem buildGo_size : ∀ (i : Nat) (a : Array Int) (n : Nat) (hn : n ≤ a.size),
    (buildGo a n hn i).size = a.size := by
  intro i
  induction i with
  | zero => intro a n hn; rfl
  | succ i ih => intro a n hn; simp only [buildGo]; rw [ih, siftDown_size]

theorem buildGo_perm : ∀ (i : Nat) (a : Array Int) (n : Nat) (hn : n ≤ a.size),
    Array.Perm (buildGo a n hn i) a := by
  intro i
  induction i with
  | zero => intro a n hn; exact Array.Perm.refl _
  | succ i ih => intro a n hn; exact (ih _ _ _).trans (siftDown_perm a n i hn)

theorem buildGo_heap : ∀ (i : Nat) (a : Array Int) (n : Nat) (hn : n ≤ a.size),
    (∀ k, i ≤ k → k < n → Ok a n k) → IsHeap (buildGo a n hn i) n := by
  intro i
  induction i with
  | zero => intro a n hn h k hk; exact h k (Nat.zero_le k) hk
  | succ i ih =>
    intro a n hn h
    apply ih
    exact siftDown_heapify a n i hn (fun k hik hk => h k (by omega) hk)

def buildHeap (a : Array Int) : Array Int := buildGo a a.size (Nat.le_refl _) a.size

theorem buildHeap_heap (a : Array Int) : IsHeap (buildHeap a) a.size := by
  apply buildGo_heap
  intro k hk hk2
  omega

-- ===== sort phase =====

def sortGo (a : Array Int) (e : Nat) (he : e ≤ a.size) : Array Int :=
  if h : 1 < e then
    let b := a.swap 0 (e - 1) (by omega) (by omega)
    sortGo (siftDown b (e - 1) 0 (by simp [b]; omega)) (e - 1) (by rw [siftDown_size]; simp [b]; omega)
  else a
termination_by e

def heapSort (a : Array Int) : Array Int :=
  sortGo (buildHeap a) a.size (by simp [buildHeap, buildGo_size])

#eval heapSort #[5, 2, 9, 1, 5, 6, -3]   -- #[-3, 1, 2, 5, 5, 6, 9]

/-- Invariant of the sort phase, with `e` the size of the heap part:
  the first `e` positions form a heap, the rest is sorted, and everything in
  the heap part is ≤ everything in the sorted part. -/
def SortInv (a : Array Int) (e : Nat) : Prop :=
  IsHeap a e ∧
  (∀ j k, e ≤ j → j ≤ k → k < a.size → a[j]! ≤ a[k]!) ∧
  (∀ k j, k < e → e ≤ j → j < a.size → a[k]! ≤ a[j]!)

def SortedArr (a : Array Int) : Prop := ∀ j k, j ≤ k → k < a.size → a[j]! ≤ a[k]!

theorem sortGo_perm : ∀ (a : Array Int) (e : Nat) (he : e ≤ a.size), Array.Perm (sortGo a e he) a := by
  intro a e he
  fun_induction sortGo a e he with
  | case1 a e he h b ih => exact ih.trans ((siftDown_perm _ _ _ _).trans (Array.swap_perm _ _))
  | case2 => exact Array.Perm.refl _

theorem sortGo_sorted : ∀ (a : Array Int) (e : Nat) (he : e ≤ a.size),
    SortInv a e → SortedArr (sortGo a e he) := by
  intro a e he
  fun_induction sortGo a e he with
  | case2 a e he h =>
    intro ⟨_, hsuf, hsplit⟩ j k hjk hk
    by_cases hj : e ≤ j
    · exact hsuf j k hj hjk hk
    · by_cases hke : e ≤ k
      · exact hsplit j k (by omega) hke hk
      · have : j = k := by omega
        subst this; exact Int.le_refl _
  | case1 a e he h b ih =>
    intro ⟨hheap, hsuf, hsplit⟩
    apply ih
    have hmax := heap_root_max a e hheap
    have hb : ∀ x, b[x]! = if x = 0 then a[e - 1]! else if x = e - 1 then a[0]! else a[x]! := by
      intro x; exact swap_getElem! a 0 (e - 1) x _ _
    have hsize : b.size = a.size := by simp [b]
    refine ⟨?_, ?_, ?_⟩
    · -- heap part: only the root may be out of place, so sift it down
      apply siftDown_root_heap
      intro k hk hk0 c hc hcn
      rw [hb, hb]
      have := hheap k (by omega) c hc (by omega)
      have : c ≠ 0 := by omega
      grind
    · -- sorted part: the old root (the largest of the heap) joins the front
      intro j k hj hjk hk
      rw [siftDown_size] at hk
      rw [siftDown_frame _ _ _ _ j hj, siftDown_frame _ _ _ _ k (by omega), hb, hb]
      by_cases hje : j = e - 1
      · by_cases hke : k = e - 1
        · subst hje; subst hke; exact Int.le_refl _
        · have := hsplit 0 k (by omega) (by omega) (by omega)
          grind
      · have := hsuf j k (by omega) hjk (by omega)
        grind
    · -- split: every value left in the heap part is ≤ every value after it
      intro k j hk hj hjs
      rw [siftDown_size] at hjs
      rw [siftDown_frame _ _ _ _ j hj]
      have key : ∀ x, x < e - 1 → b[x]! ≤ b[j]! := by
        intro x hx
        rw [hb, hb]
        by_cases hje : j = e - 1
        · have := hmax (e - 1) (by omega)
          have := hmax x (by omega)
          grind
        · have := hsplit (e - 1) j (by omega) (by omega) (by omega)
          have := hsplit x j (by omega) (by omega) (by omega)
          grind
      exact siftDown_prefix b (e - 1) 0 _ (fun v => v ≤ b[j]!) key k hk

theorem heapSort_perm (a : Array Int) : Array.Perm (heapSort a) a :=
  (sortGo_perm _ _ _).trans (buildGo_perm _ _ _ _)

theorem heapSort_sorted (a : Array Int) : SortedArr (heapSort a) := by
  apply sortGo_sorted
  refine ⟨?_, ?_, ?_⟩
  · have := buildHeap_heap a
    simpa [buildHeap, buildGo_size] using this
  · intro j k hj hjk hk; simp [buildHeap, buildGo_size] at hk; omega
  · intro k j hk hj hjs; simp [buildHeap, buildGo_size] at hjs; omega

theorem heapSort_spec (a : Array Int) : SortedArr (heapSort a) ∧ Array.Perm (heapSort a) a :=
  ⟨heapSort_sorted a, heapSort_perm a⟩
