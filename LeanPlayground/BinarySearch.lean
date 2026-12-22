/-
# Algorithm 2 : Binary search

Binary search is an efficient algorithm for finding a target value within a
sorted array by repeatedly dividing the search interval in half.

The `binarySearch` function defined below implements the binary search
algorithm in Lean. It takes a sorted array `arr` and a target `x`, and
returns `some i` if it finds `x` at index `i`, or `none` if `x` is not in the
array. The function itself does very little: it calls the helper function
`bsGo` with the whole array as the search range, from index `0` up to
`arr.size`. The helper function `bsGo arr x lo hi` does the actual searching, in the
range `[lo, hi)`: the indices from `lo` up to, but not including, `hi`.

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

/-

`Note` : That the  `binarySearch` does not check that the array is sorted: checking
would mean looking at every element, which would take away the speed that
makes binary search useful. Providing a sorted array is the caller's
responsibility. This is called a precondition.

Lets look at whats the ouput if the array is not sorted:

-/

#eval binarySearch #[8, 1, 12, 3, 7, 4] 12
#eval binarySearch #[8, 1, 3, 12, 7, 4] 12
#eval binarySearch #[8, 12, 1, 3, 7, 4] 12
#eval binarySearch #[8, 1, 12, 3, 7, 4] 12
#eval binarySearch #[12, 1, 8, 3, 7, 4] 12
#eval binarySearch #[4, 1, 8, 3, 7, 12] 12

/-
We can see that If the array is not sorted, the function still always stops, and if it
returns `some i`, then `arr[i]` really is `x`. But it may return `none` even
though `x` is in the array, because it can throw away the half that contains
`x`.

The spec reflects this: the "found" part holds for every array, while the
"not found" part only holds when the array is sorted.

When a function has a precondition, like "the array must be sorted", there are four
things worth verifying:

1. Correctness under the precondition (essential)

   This verifies what the function returns when the caller does what is
   expected of it. In our case, the caller is expected to provide a sorted
   array. In return, binary search promises to find `x` exactly when it is in
   the array.

   To verify this, we first need to state the promise precisely. Written out
in full, the spec reads:

  For every array `arr` and target `x`, if `arr` is sorted, then:
    a. `binarySearch arr x` returns `some i`, where `i` is a valid index
       with `arr[i] = x`, if and only if `x` is in the array;
    b. `binarySearch arr x` returns `none` if and only if `x` is not in the
       array.

Let's translate part (a) into Lean, one piece at a time.

Step 1: "for every array `arr` and every number `x`":

  ∀ (arr : Array Int) (x : Int), …

Step 2: "if `arr` is sorted":

  ∀ (arr : Array Int) (x : Int), Sorted arr → …

Step 3: "the search returns position `i`". We must first say where `i`
comes from: "there is a position `i`":

  ∃ (i : Nat), binarySearch arr x = some i

Step 4: `i` is a valid index, and the value there is `x`.
Lean only lets us write `arr[i]` once it has a proof `h` that `i < arr.size`, so the proof
goes next to `i`:

  ∃ (i : Nat) (h : i < arr.size), binarySearch arr x = some i ∧ arr[i] = x

Step 5: "… if and only if `x` is in the array":

  (∃ (i : Nat) (h : i < arr.size), binarySearch arr x = some i ∧ arr[i] = x) ↔ x ∈ arr

Putting steps 1, 2 and 5 together, part (a) in full:

  ∀ (arr : Array Int) (x : Int), Sorted arr →
    ((∃ (i : Nat) (h : i < arr.size), binarySearch arr x = some i ∧ arr[i] = x) ↔ x ∈ arr)

Now part (b), "returns `none` if and only if `x` is not in the array":

  binarySearch arr x = none ↔ x ∉ arr

Finally, both parts must hold, so we join them with `∧`. This gives the
full spec:

```
  theorem binarySearch_correct : ∀ (arr : Array Int) (x : Int), Sorted arr →
      ((∃ (i : Nat) (h : i < arr.size), binarySearch arr x = some i ∧ arr[i] = x) ↔ x ∈ arr) ∧
      (binarySearch arr x = none ↔ x ∉ arr)
```
# What "sorted" means

The spec of binary search only holds for a sorted array, so before we can
state it, we need to tell Lean what "sorted" means. Lean doesn't know this
word: `Sorted` is just a name until we define it.


In plain English:

  An array is sorted in ascending order if each value is less than or equal
  to the value right after it.

For example, `#[1, 3, 4, 7]` is sorted, because 1 ≤ 3, 3 ≤ 4 and 4 ≤ 7.
`#[1, 4, 3]` is not sorted, because 4 is followed by 3, and 4 > 3.

Translated into Lean, piece by piece:

  * "for every position `i`"                         →  `∀ (i : Nat)`
  * "that has a position right after it"             →  `(h : i + 1 < arr.size)`
  * "the value at `i` is ≤ the value right after"    →  `arr[i] ≤ arr[i + 1]`

The proof `h` is needed because Lean only allows `arr[i]` and `arr[i + 1]`
once it knows both positions are inside the array. One proof is enough:
if `i + 1` is inside the array, then so is `i`.

```
def Sorted (arr : Array Int) : Prop :=
  ∀ (i : Nat) (h : i + 1 < arr.size), arr[i] ≤ arr[i + 1]
```


`Sorted arr` is a statement (a `Prop`) about `arr`, not a function that
computes `true` or `false`. From now on, wherever a theorem says
`Sorted arr`, it means the whole `∀` statement above.


With "sorted" defined, we can now state what binary search promises.


-/
-- defining what does sorted means : 2
def Sorted (arr : Array Int) : Prop :=
  ∀ (i : Nat) (h : i + 1 < arr.size), arr[i] ≤ arr[i + 1]

theorem bsGo_sound : ∀ (arr : Array Int) (x : Int) (lo hi i : Nat),
    bsGo arr x lo hi = some i → ∃ (h : i < arr.size), arr[i] = x := by
  intro arr x lo hi i
  fun_induction bsGo arr x lo hi with
  | case1 lo hi h mid hm hfound =>
    -- found: the result is some mid, so i = mid, and arr[mid] = x
    intro hres
    have hmi : mid = i := Option.some.inj hres
    subst hmi
    exact Exists.intro hm hfound
  | case2 lo hi h mid hm hne hlt ih =>
    -- go right: the answer comes from the next call
    intro hres
    exact ih hres
  | case3 lo hi h mid hm hne hlt ih =>
    -- go left: the answer comes from the next call
    intro hres
    exact ih hres
  | case4 lo hi h mid hm =>
    -- returns none, so it can't be some i
    intro hres
    cases hres
  | case5 lo hi h =>
    -- returns none, so it can't be some i
    intro hres
    cases hres

-- For any array, any target x and any position i: if the search returns some i,
-- then the value at position i is x.
theorem binarySearch_sound : ∀ (arr : Array Int) (x : Int) (i : Nat),
    binarySearch arr x = some i → ∃ (h : i < arr.size), arr[i] = x := by
    intro arr x i hres
    unfold binarySearch at hres
    exact bsGo_sound arr x 0 arr.size i hres

theorem sorted_any_two : ∀ (arr : Array Int), Sorted arr →
    ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j] := by
  intro arr hs i j hi hj hij
  induction j with
  | zero =>
    -- j = 0, and i ≤ j, so i = 0: compare position 0 with itself
    have hi0 : i = 0 := by omega
    subst hi0
    exact Int.le_refl arr[0]
  | succ k ih =>
    -- j = k + 1
    by_cases hik : i = k + 1
    · -- i = j: compare a position with itself
      subst hik
      exact Int.le_refl arr[k + 1]
    · -- i ≤ k: chain arr[i] ≤ arr[k] (induction) and arr[k] ≤ arr[k + 1] (neighbours)
      have h1 : arr[i] ≤ arr[k] := ih (by omega) (by omega)
      have h2 : arr[k] ≤ arr[k + 1] := hs k hj
      exact Int.le_trans h1 h2
/-
For any array, target x, and range [lo, hi):
if the array is sorted,
and the range doesn't go past the end of the array (hi ≤ arr.size),
and searching that range returns none,
then no position in the range holds x.
-/
theorem bsGo_complete : ∀ (arr : Array Int) (x : Int) (lo hi : Nat),
    Sorted arr → hi ≤ arr.size → bsGo arr x lo hi = none →
    ∀ (i : Nat) (h : i < arr.size), lo ≤ i → i < hi → arr[i] ≠ x := by
  intro arr x lo hi hs
  fun_induction bsGo arr x lo hi with
    | case1 lo hi h mid hm hfound =>
    intro hsz hn
    cases hn
    | case2 lo hi h mid hm hne hlt ih =>
    intro hsz hn i hvalid hlo hhi
    by_cases hright : mid + 1 ≤ i
    · -- i is in the part still searched: the induction hypothesis covers it
      exact ih hsz hn i hvalid hright hhi
    · -- i ≤ mid, in the thrown-away part: arr[i] ≤ arr[mid] < x
      have hle : arr[i] ≤ arr[mid] := sorted_any_two arr hs i mid hvalid hm (by omega)
      intro heq
      rw [heq] at hle
      exact absurd hlt (Int.not_lt.mpr hle)
    | case3 lo hi h mid hm hne hlt ih =>
    intro hsz hn i hvalid hlo hhi
    by_cases hleft : i < mid
    · -- i is in the part still searched: the induction hypothesis covers it
      exact ih (by omega) hn i hvalid hlo hleft
    · -- i ≥ mid, in the thrown-away part: x < arr[mid] ≤ arr[i]
      have hge : arr[mid] ≤ arr[i] := sorted_any_two arr hs mid i hm hvalid (by omega)
      intro heq
      rw [heq] at hge
      have hgt : x < arr[mid] := by
        have := Int.lt_or_gt_of_ne hne
        omega
      exact absurd hgt (Int.not_lt.mpr hge)
    | case4 lo hi h mid hm =>
    intro hsz hn i hvalid hlo hhi
    exact absurd (by omega : mid < arr.size) hm
    | case5 lo hi h =>
    intro hsz hn i hvalid hlo hhi
    exact absurd (by omega : lo < hi) h


-- For any array and target: if the array is sorted, and the search returns none,
-- then x is not in the array.
theorem binarySearch_complete : ∀ (arr : Array Int) (x : Int), Sorted arr →
    binarySearch arr x = none → x ∉ arr := by
    intro arr x hs hnone
    -- assume x is in the array, and find a contradiction
    intro hmem
    -- x is in the array, so some valid position i holds x
    obtain ⟨i, h, heq⟩ := Array.mem_iff_getElem.mp hmem
    unfold binarySearch at hnone
    -- the search of [0, arr.size) returned none, so no position in it holds x
    exact bsGo_complete arr x 0 arr.size hs (Nat.le_refl arr.size) hnone i h (Nat.zero_le i) h heq


-- Correctness under the precondition (essential)
/-
binarySearch_spec
 ├── binarySearch_sound
 │    └── bsGo_sound
 └── binarySearch_complete
      └── bsGo_complete
           └── sorted_any_two
-/
theorem binarySearch_spec : ∀ (arr : Array Int) (x : Int), Sorted arr →
         ((∃ (i : Nat) (h : i < arr.size), binarySearch arr x = some i ∧ arr[i] = x) ↔ x ∈ arr) ∧
         (binarySearch arr x = none ↔ x ∉ arr) := by
         intro arr x hs
         apply And.intro -- It turns the goal "A and B" into the two goals "A" and "B".
         · apply Iff.intro -- part (a) has two directions too
           · -- (a) 1: found at i with arr[i] = x, so x is in the array
             intro hfound
             obtain ⟨i, h, _hres, heq⟩ := hfound
             have hmem : arr[i] ∈ arr := Array.getElem_mem h
             rw [heq] at hmem
             exact hmem
           · -- (a) 2: x is in the array, so the search finds it
             intro hmem
             cases hres : binarySearch arr x with
             | none =>
               -- impossible: Fact B says x is not in the array
               have hnot := binarySearch_complete arr x hs hres
               exact absurd hmem hnot
             | some i =>
               -- Fact A gives arr[i] = x
               have hA := binarySearch_sound arr x i hres
               obtain ⟨h, heq⟩ := hA
               -- Nicer syntax: `exact ⟨i, h, rfl, heq⟩`
               exact Exists.intro i (Exists.intro h (And.intro rfl heq))
         · apply Iff.intro -- Just as And.intro splits an ∧, Iff.intro splits an `↔`
           · -- (b) 1: returns none, so x is not in the array: this is Fact B
             intro hnone
             exact binarySearch_complete arr x hs hnone
           · intro hnot -- Goal: A → B, this line put "A" in the list of things Lean knows
             cases hres : binarySearch arr x with
             | none => rfl
             | some i =>
              have hA := binarySearch_sound arr x i hres
              obtain ⟨ h, heq ⟩  := hA
              have hmem : arr[i] ∈ arr := Array.getElem_mem h
              rw [heq] at hmem
              exact absurd hmem hnot

theorem binarySearch_spec_2 :  ∀ (arr : Array Int) (x : Int), Sorted arr →
         ((∃ (i : Nat) (h : i < arr.size), binarySearch arr x = some i ∧ arr[i] = x) ↔ x ∈ arr) ∧
         (binarySearch arr x = none ↔ x ∉ arr) := by
         intro arr x hs
         apply And.intro
         . apply Iff.intro
           . intro hfound
             obtain ⟨ i , h , hres, heq ⟩ := hfound
             have hmem : arr[i] ∈ arr := Array.getElem_mem h
             rw [heq] at hmem
             exact hmem
           . intro hmem
             cases hres : binarySearch arr x with
             | none =>
               have hnot := binarySearch_complete arr x hs hres
               exact absurd hmem hnot
             | some i =>
               have hA := binarySearch_sound arr x i hres
               obtain ⟨h, heq⟩ := hA
               apply Exists.intro i
               apply Exists.intro h
               apply And.intro
               . rfl
               . exact heq
         . apply Iff.intro
           . intro hnone
             exact binarySearch_complete arr x hs hnone
           . intro hnot -- Lean knows that target is not in array, show that the search returns none
             cases hres : binarySearch arr x with
             | none => rfl
             | some i =>
             have hA := binarySearch_sound arr x i hres
             obtain ⟨ h, heq ⟩ := hA
             have hmem : arr[i] ∈ arr := Array.getElem_mem h
             rw [heq] at hmem
             exact absurd hmem hnot

/-

2. What holds even without the precondition (essential):

   This verifies what the function still guarantees when the caller breaks the precondition.
   In our case, even for an unsorted array, binary search always stops, and if it returns
   `some i`, then `arr[i] = x`. The only thing that can go wrong is a false `none`.
   This tells the caller exactly how bad things can get.

3. That the precondition is really needed (good practice): This verifies that the
   precondition is not stronger than necessary, by showing that without it the
   function can really fail. In our case, a counterexample is enough:
   `binarySearch #[8, 1, 12, 3, 7, 4] 12` returns `none`, even though 12 is at
   index 2. So the condition "the array is sorted" is not just there to make the
   proof easier.

4. That callers can meet the precondition (optional, but strong): This verifies that
   the precondition can be satisfied in practice, by combining the function with
   another verified function that provides it. In our case, sorting the array first
   with a verified sort (such as merge sort) gives a sorted array, so
   `binarySearch (mergeSort arr) x` needs no precondition at all: one function's
   guarantee becomes the next function's precondition.

The first two are essential; the others make the verification stronger.

-/
