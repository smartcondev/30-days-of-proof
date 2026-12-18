/-
# Heapify (sift-down) on a max-heap stored in an array

A max-heap stored in an array: the children of position `k` are at
`2k + 1` and `2k + 2`, and every parent is ≥ its children. We work on the
first `n` positions of the array (the rest is ignored), so heap sort can
reuse this with a shrinking heap.

`siftDown a n i`: if the value at `i` is smaller than one of its children,
swap it with the larger child, and continue from that child.

Spec in English:
  1. Same elements: the result is a permutation of the input
     (`siftDown_perm`), and has the same size (`siftDown_size`).
  2. Heap: if every node except `i` already satisfies the heap property,
     then after sifting down at `i` every node does (`siftDown_heap`).
     Two common special cases:
       * root: if both subtrees of the root are heaps, sifting down from the
         root gives a heap (`siftDown_root_heap`);
       * heapify: if every node after `i` is fine, then after sifting down
         at `i`, every node from `i` on is fine (`siftDown_heapify`, used
         to build a heap bottom-up).

Measure (why it stops): `n - i`. Each swap moves `i` down to a child,
  which has a larger index.

Invariant (`AlmostHeap a n s i`): every node from `s` on, except `i`, is
  fine; and the children of `i` are ≤ the parent of `i`. The second part
  is what makes the swap safe for the parent of `i`.

Also proved for heap sort: sifting down never changes positions ≥ n
  (`siftDown_frame`), keeps every value in the first n positions coming
  from the first n positions (`siftDown_prefix`), and in a heap the root
  is the largest value (`heap_root_max`).
-/

-- ===== Choosing the largest of a node and its children =====

def bigger (a : Array Int) (n i c : Nat) : Nat :=
  if c < n ∧ a[i]! < a[c]! then c else i

def largest (a : Array Int) (n i : Nat) : Nat :=
  bigger a n (bigger a n i (2 * i + 1)) (2 * i + 2)

theorem largest_cases (a : Array Int) (n i : Nat) :
    largest a n i = i ∨ largest a n i = 2 * i + 1 ∨ largest a n i = 2 * i + 2 := by
  unfold largest bigger; split <;> split <;> simp_all

theorem largest_lt (a : Array Int) (n i : Nat) (h : i < n) : largest a n i < n := by
  unfold largest bigger; split <;> split <;> omega

theorem largest_ge_self (a : Array Int) (n i : Nat) : a[i]! ≤ a[largest a n i]! := by
  unfold largest bigger; split <;> split <;> omega

theorem largest_ge_left (a : Array Int) (n i : Nat) (h : 2 * i + 1 < n) :
    a[2 * i + 1]! ≤ a[largest a n i]! := by
  unfold largest bigger; split <;> split <;> omega

theorem largest_ge_right (a : Array Int) (n i : Nat) (h : 2 * i + 2 < n) :
    a[2 * i + 2]! ≤ a[largest a n i]! := by
  unfold largest bigger; split <;> split <;> omega

theorem swap_getElem! (a : Array Int) (i j k : Nat) (hi : i < a.size) (hj : j < a.size) :
    (a.swap i j hi hj)[k]! = if k = i then a[j]! else if k = j then a[i]! else a[k]! := by
  by_cases hk : k < a.size
  · rw [getElem!_pos (a.swap i j hi hj) k (by simpa using hk), Array.getElem_swap]
    grind
  · rw [getElem!_neg (a.swap i j hi hj) k (by simpa using hk)]
    have : k ≠ i := by omega
    have : k ≠ j := by omega
    simp [*]

theorem largest_ge_i (a : Array Int) (n i : Nat) : i ≤ largest a n i := by
  rcases largest_cases a n i with h | h | h <;> omega

def siftDown (a : Array Int) (n i : Nat) (hn : n ≤ a.size) : Array Int :=
  if h : i < n ∧ largest a n i ≠ i then
    have hm : largest a n i < n := largest_lt a n i h.1
    siftDown (a.swap i (largest a n i) (by omega) (by omega)) n (largest a n i) (by simpa using hn)
  else a
termination_by n - i
decreasing_by
  have := largest_ge_i a n i
  omega

theorem siftDown_size : ∀ (a : Array Int) (n i : Nat) (hn : n ≤ a.size), (siftDown a n i hn).size = a.size := by
  intro a n i hn
  fun_induction siftDown a n i hn <;> simp_all

theorem siftDown_perm : ∀ (a : Array Int) (n i : Nat) (hn : n ≤ a.size), Array.Perm (siftDown a n i hn) a := by
  intro a n i hn
  fun_induction siftDown a n i hn with
  | case1 a i hn h hm ih => exact ih.trans (Array.swap_perm _ _)
  | case2 a i hn h => exact Array.Perm.refl _


-- ===== The heap property =====

/-- Parent-child property at node k, inside the first n positions. -/
def Ok (a : Array Int) (n k : Nat) : Prop :=
  ∀ c, (c = 2 * k + 1 ∨ c = 2 * k + 2) → c < n → a[c]! ≤ a[k]!

def IsHeap (a : Array Int) (n : Nat) : Prop := ∀ k, k < n → Ok a n k

def AlmostHeap (a : Array Int) (n s i : Nat) : Prop :=
  (∀ k, s ≤ k → k < n → k ≠ i → Ok a n k) ∧
  (∀ c, (c = 2 * i + 1 ∨ c = 2 * i + 2) → c < n → s < i → a[c]! ≤ a[(i - 1) / 2]!)

theorem almost_step (a : Array Int) (n s i : Nat) (hn : n ≤ a.size) (hi : i < n) (hsi : s ≤ i)
    (hm : largest a n i ≠ i) (h : AlmostHeap a n s i) :
    AlmostHeap (a.swap i (largest a n i) (by have := largest_lt a n i hi; omega) (by have := largest_lt a n i hi; omega)) n s (largest a n i) := by
  have hlt := largest_lt a n i hi
  have hcases := largest_cases a n i
  have hself := largest_ge_self a n i
  have hl := largest_ge_left a n i
  have hr := largest_ge_right a n i
  obtain ⟨hok, hpar⟩ := h
  constructor
  · intro k hsk hk hkm c hc hcn
    rw [swap_getElem!, swap_getElem!]
    by_cases hki : k = i
    · subst hki
      -- new a[i] is old a[m], the largest of i and its children
      grind
    · by_cases hkp : s < i ∧ k = (i - 1) / 2
      · -- k is the parent of i
        have := hok k hsk hk hki c hc hcn
        grind
      · have := hok k hsk hk hki c hc hcn
        have : c ≠ largest a n i := by grind
        grind
  · intro c hc hcn hpos
    rw [swap_getElem!, swap_getElem!]
    have hmn : largest a n i ≠ i := hm
    have := hok (largest a n i) (by omega) hlt hm c hc hcn
    grind

theorem siftDown_heap : ∀ (a : Array Int) (n s i : Nat) (hn : n ≤ a.size), s ≤ i →
    AlmostHeap a n s i → ∀ k, s ≤ k → k < n → Ok (siftDown a n i hn) n k := by
  intro a n s i hn
  fun_induction siftDown a n i hn with
  | case1 a i hn h hm ih =>
    intro hsi hal
    exact ih (by have := largest_ge_i a n i; omega) (almost_step a n s i hn h.1 hsi h.2 hal)
  | case2 a i hn h =>
    intro hsi hal k hsk hk
    by_cases hki : k = i
    · subst hki
      have heq : largest a n k = k := by omega
      intro c hc hcn
      rcases hc with hc | hc
      · have := largest_ge_left a n k (by omega); rw [heq] at this; subst hc; exact this
      · have := largest_ge_right a n k (by omega); rw [heq] at this; subst hc; exact this
    · exact hal.1 k hsk hk hki

/-- Heapify at node `i`: if every node after `i` is fine, then after sifting
    down at `i`, every node from `i` on is fine. (Used by `buildHeap`.) -/
theorem siftDown_heapify : ∀ (a : Array Int) (n i : Nat) (hn : n ≤ a.size),
    (∀ k, i < k → k < n → Ok a n k) → ∀ k, i ≤ k → k < n → Ok (siftDown a n i hn) n k := by
  intro a n i hn h
  apply siftDown_heap a n i i hn (Nat.le_refl i)
  exact ⟨fun k hik hk hki => h k (by omega) hk, fun c _ _ hlt => absurd hlt (by omega)⟩

/-- The root case: if both subtrees of the root are heaps (every node except
    the root is fine), then sifting down from the root gives a heap. -/
theorem siftDown_root_heap : ∀ (a : Array Int) (n : Nat) (hn : n ≤ a.size),
    (∀ k, k < n → k ≠ 0 → Ok a n k) → IsHeap (siftDown a n 0 hn) n := by
  intro a n hn h k hk
  exact siftDown_heapify a n 0 hn (fun k h0 hk => h k hk (by omega)) k (Nat.zero_le k) hk

#eval siftDown #[1, 9, 8, 7, 6, 5, 4] 7 0 (by decide)   -- #[9, 7, 8, 1, 6, 5, 4]

theorem siftDown_frame : ∀ (a : Array Int) (n i : Nat) (hn : n ≤ a.size) (k : Nat),
    n ≤ k → (siftDown a n i hn)[k]! = a[k]! := by
  intro a n i hn k
  fun_induction siftDown a n i hn with
  | case1 a i hn h hm ih =>
    intro hk
    rw [ih hk, swap_getElem!]
    have := largest_lt a n i h.1
    grind
  | case2 => intro _; rfl

theorem siftDown_prefix : ∀ (a : Array Int) (n i : Nat) (hn : n ≤ a.size) (P : Int → Prop),
    (∀ k, k < n → P a[k]!) → ∀ k, k < n → P (siftDown a n i hn)[k]! := by
  intro a n i hn P
  fun_induction siftDown a n i hn with
  | case1 a i hn h hm ih =>
    intro hP
    apply ih
    intro k hk
    rw [swap_getElem!]
    have := largest_lt a n i h.1
    split
    · exact hP _ (by omega)
    · split
      · exact hP _ h.1
      · exact hP k hk
  | case2 => intro hP; exact hP

theorem heap_root_max (a : Array Int) (e : Nat) (h : IsHeap a e) : ∀ k, k < e → a[k]! ≤ a[0]! := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0; exact Int.le_refl _
    · have hp := ih ((k - 1) / 2) (by omega) (by omega)
      have hok := h ((k - 1) / 2) (by omega) k (by omega) hk
      omega

