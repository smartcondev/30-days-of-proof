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


/-
## Proving the spec

We split the proof into small steps:

  Step 1. From "neighbours are in order" to "any two positions are in order".
  Step 2. Fact A (sound): if `bsGo` returns `some i`, then `arr[i] = x`.
  Step 3. Fact B (complete): if the array is sorted and `bsGo` returns `none`,
          then no position in the range `[lo, hi)` holds `x`.
  Step 4. The spec, built from facts A and B.

Facts A and B are about `bsGo` with any `lo` and `hi`, because `lo` and `hi`
change at every recursive call, and the induction needs the fact for the
next call.
-/

/-
### Step 1: any two positions are in order

Our `Sorted` only talks about neighbours. The proof needs more: "everything
before `mid` is ≤ `arr[mid]`". We get it by chaining neighbours:
  arr[i] ≤ arr[i + 1] ≤ … ≤ arr[j].
In the proof, this chain is an induction on `j`.
-/
theorem sorted_any_two : ∀ (arr : Array Int), Sorted arr →
    ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j] := by
  intro arr hs i j hi hj hij
  induction j with
  | zero =>
    -- j = 0, so i = 0: compare a position with itself
    have : i = 0 := by omega
    subst this
    exact Int.le_refl _
  | succ k ih =>
    by_cases hik : i = k + 1
    · -- i = j: compare a position with itself
      subst hik
      exact Int.le_refl _
    · -- arr[i] ≤ arr[k] (induction), and arr[k] ≤ arr[k + 1] (neighbours)
      have h1 := ih (by omega) (by omega)
      have h2 := hs k hj
      omega

/-
### Step 2: Fact A (sound)

If `bsGo` returns `some i`, then `i` is a valid index and `arr[i] = x`.
This holds for every array, sorted or not: `bsGo` only returns `some mid`
right after checking `arr[mid] = x`.
-/
theorem bsGo_sound : ∀ (arr : Array Int) (x : Int) (lo hi i : Nat),
    bsGo arr x lo hi = some i → ∃ (h : i < arr.size), arr[i] = x := by
  intro arr x lo hi i
  fun_induction bsGo arr x lo hi <;> grind

/-
### Step 3: Fact B (complete), the loop invariant

If the array is sorted, `hi ≤ arr.size`, and `bsGo` returns `none`, then no
position in `[lo, hi)` holds `x`. In other words: if `x` is in the array,
it is inside the range still being searched.

The interesting cases are the two recursive calls:
  * `arr[mid] < x`: the search continues on `[mid + 1, hi)`. Positions from
    there on are covered by the induction hypothesis. Positions up to `mid`
    hold values ≤ `arr[mid] < x` (Step 1), so none of them is `x`.
  * `arr[mid] > x`: the search continues on `[lo, mid)`. Positions before
    `mid` are covered by the induction hypothesis. Positions from `mid` on
    hold values ≥ `arr[mid] > x` (Step 1), so none of them is `x`.
-/
theorem bsGo_complete : ∀ (arr : Array Int) (x : Int) (lo hi : Nat),
    Sorted arr → hi ≤ arr.size → bsGo arr x lo hi = none →
    ∀ (i : Nat) (hi' : i < arr.size), lo ≤ i → i < hi → arr[i] ≠ x := by
  intro arr x lo hi hs
  have hpair := sorted_any_two arr hs
  fun_induction bsGo arr x lo hi with
  | case1 lo hi h mid hm heq =>
    -- arr[mid] = x: the search returned `some`, so it did not return `none`
    grind
  | case2 lo hi h mid hm hne hlt ih =>
    -- arr[mid] < x: the search continued on [mid + 1, hi)
    intro hsz hn i hi' hlo hhi
    by_cases hc : mid + 1 ≤ i
    · exact ih hsz hn i hi' hc hhi
    · -- i ≤ mid, so arr[i] ≤ arr[mid] < x
      have := hpair i mid hi' hm (by omega)
      omega
  | case3 lo hi h mid hm hne hlt ih =>
    -- arr[mid] > x: the search continued on [lo, mid)
    intro hsz hn i hi' hlo hhi
    by_cases hc : i < mid
    · exact ih (by omega) hn i hi' hlo hc
    · -- mid ≤ i, so arr[i] ≥ arr[mid] > x
      have := hpair mid i hm hi' (by omega)
      grind
  | case4 =>
    -- mid ≥ arr.size: impossible, since lo < hi ≤ arr.size
    grind
  | case5 =>
    -- the range is empty: there is no position i with lo ≤ i < hi
    grind

/-
### Step 4: the spec

`binarySearch arr x` is `bsGo arr x 0 arr.size`, so facts A and B apply with
`lo = 0` and `hi = arr.size` (the whole array). Then each direction follows:

  (a) →  found at `i` with `arr[i] = x`  ⇒  `x` is in the array.
  (a) ←  `x` is in the array  ⇒  the result is not `none` (fact B), so it is
         `some i`, and `arr[i] = x` (fact A).
  (b) →  `none`  ⇒  `x` is not in the array (fact B).
  (b) ←  `x` is not in the array  ⇒  the result is not `some i`, since then
         `arr[i] = x` (fact A) would put `x` in the array.

Two library facts connect positions with membership:
  * `Array.getElem_mem`:    `arr[i]` is an element of `arr`;
  * `Array.mem_iff_getElem`: `x ∈ arr` exactly when some position holds `x`.
-/

-- Correctness under the precondition (essential)
theorem binarySearch_correct : ∀ (arr : Array Int) (x : Int), Sorted arr →
         ((∃ (i : Nat) (h : i < arr.size), binarySearch arr x = some i ∧ arr[i] = x) ↔ x ∈ arr) ∧
         (binarySearch arr x = none ↔ x ∉ arr) := by
  intro arr x hs
  -- Fact A and fact B for the whole array
  have hA : ∀ i, binarySearch arr x = some i → ∃ (h : i < arr.size), arr[i] = x :=
    fun i h => bsGo_sound arr x 0 arr.size i h
  have hB : binarySearch arr x = none → ∀ (i : Nat) (h : i < arr.size), arr[i] ≠ x :=
    fun hn i h => bsGo_complete arr x 0 arr.size hs (Nat.le_refl _) hn i h (Nat.zero_le i) h
  apply And.intro
  · -- part (a)
    apply Iff.intro
    · -- (a) →: found at i with arr[i] = x, so x is in the array
      intro hex
      obtain ⟨i, h, _hsome, heq⟩ := hex
      rw [← heq]
      exact Array.getElem_mem h
    · -- (a) ←: x is in the array, so it is found
      intro hmem
      cases hres : binarySearch arr x with
      | none =>
        -- impossible: fact B says x is not in the array
        obtain ⟨i, h, heq⟩ := Array.mem_iff_getElem.mp hmem
        exact absurd heq (hB hres i h)
      | some i =>
        -- fact A gives arr[i] = x
        obtain ⟨h, heq⟩ := hA i hres
        -- Nicer syntax: `exact ⟨i, h, rfl, heq⟩`
        exact Exists.intro i (Exists.intro h (And.intro rfl heq))
  · -- part (b)
    apply Iff.intro
    · -- (b) →: returns none, so x is not in the array (fact B)
      intro hn hmem
      obtain ⟨i, h, heq⟩ := Array.mem_iff_getElem.mp hmem
      exact hB hn i h heq
    · -- (b) ←: x is not in the array, so the result is none
      intro hnot
      cases hres : binarySearch arr x with
      | none => rfl
      | some i =>
        -- impossible: fact A would put x in the array
        obtain ⟨h, heq⟩ := hA i hres
        rw [← heq] at hnot
        exact absurd (Array.getElem_mem h) hnot



/-

2. What holds even without the precondition (essential): This verifies what the
   function still guarantees when the caller breaks the precondition. In our case,
   even for an unsorted array, binary search always stops, and if it returns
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
