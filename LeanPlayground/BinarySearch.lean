/-
# Binary search

Spec in English (for a sorted array `arr` and a target `x`):
  1. Sound:    if `binarySearch arr x` returns `some i`, then `i` is a valid
               index and `arr[i] = x`.
  2. Complete: if it returns `none`, then `x` is not anywhere in the array.
  Part 1 holds for any array. Part 2 needs the array to be sorted.
  Part 2 is what rules out a function that always returns `none`.

Measure (why it stops): `hi - lo`, the size of the range still to search.
  Each step either returns, or continues on [mid + 1, hi) or [lo, mid),
  both strictly smaller than [lo, hi).

Invariant (why it's right): if `x` is in the array, it lies in [lo, hi).
  In the proof this appears as `bsGo_complete`: if the search of [lo, hi)
  returns `none`, then no index in [lo, hi) holds `x`.
  The indices thrown away at each step are safe because of sortedness:
    * if arr[mid] < x, everything at or before mid is ≤ arr[mid] < x;
    * if arr[mid] > x, everything at or after mid is ≥ arr[mid] > x.
-/

def bsGo (arr : Array Int) (x : Int) (lo hi : Nat) : Option Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if hm : mid < arr.size then
      if arr[mid] = x then some mid
      else if arr[mid] < x then bsGo arr x (mid + 1) hi
      else bsGo arr x lo mid
    else none
  else none
termination_by hi - lo

def binarySearch (arr : Array Int) (x : Int) : Option Nat :=
  bsGo arr x 0 arr.size

#eval binarySearch #[1, 3, 4, 7, 8, 12] 7    -- some 3
#eval binarySearch #[1, 3, 4, 7, 8, 12] 5    -- none

/-- An array is sorted if every element is ≤ every element after it. -/
def Sorted (arr : Array Int) : Prop :=
  ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j]

-- ===== Part 1: sound =====

theorem bsGo_sound : ∀ (arr : Array Int) (x : Int) (lo hi i : Nat),
    bsGo arr x lo hi = some i → ∃ h : i < arr.size, arr[i] = x := by
  intro arr x lo hi i
  fun_induction bsGo arr x lo hi <;> grind

theorem binarySearch_sound : ∀ (arr : Array Int) (x : Int) (i : Nat),
    binarySearch arr x = some i → ∃ h : i < arr.size, arr[i] = x := by
  intro arr x i h
  exact bsGo_sound arr x 0 arr.size i h

-- ===== Part 2: complete (the loop invariant) =====

theorem bsGo_complete : ∀ (arr : Array Int) (x : Int) (lo hi : Nat),
    Sorted arr → hi ≤ arr.size → bsGo arr x lo hi = none →
    ∀ (i : Nat) (hi' : i < arr.size), lo ≤ i → i < hi → arr[i] ≠ x := by
  intro arr x lo hi hs
  fun_induction bsGo arr x lo hi with
  | case1 lo hi h mid hm heq =>
    -- arr[mid] = x: the search returned `some`, not `none`
    grind
  | case2 lo hi h mid hm hne hlt ih =>
    -- arr[mid] < x: the search continued on [mid + 1, hi)
    intro hsz hn i hi' hlo hhi
    by_cases hc : mid + 1 ≤ i
    · exact ih hsz hn i hi' hc hhi
    · -- i ≤ mid, so arr[i] ≤ arr[mid] < x
      have := hs i mid hi' hm (by omega)
      omega
  | case3 lo hi h mid hm hne hlt ih =>
    -- arr[mid] > x: the search continued on [lo, mid)
    intro hsz hn i hi' hlo hhi
    by_cases hc : i < mid
    · exact ih (by omega) hn i hi' hlo hc
    · -- mid ≤ i, so arr[i] ≥ arr[mid] > x
      have := hs mid i hm hi' (by omega)
      grind
  | case4 => grind
  | case5 => grind

theorem binarySearch_complete : ∀ (arr : Array Int) (x : Int),
    Sorted arr → binarySearch arr x = none →
    ∀ (i : Nat) (h : i < arr.size), arr[i] ≠ x := by
  intro arr x hs hn i h
  exact bsGo_complete arr x 0 arr.size hs (Nat.le_refl _) hn i h (Nat.zero_le i) h

-- ===== The full spec =====

theorem binarySearch_spec : ∀ (arr : Array Int) (x : Int), Sorted arr →
    (∀ i, binarySearch arr x = some i → ∃ h : i < arr.size, arr[i] = x) ∧
    (binarySearch arr x = none → ∀ (i : Nat) (h : i < arr.size), arr[i] ≠ x) := by
  intro arr x hs
  exact ⟨binarySearch_sound arr x, binarySearch_complete arr x hs⟩
