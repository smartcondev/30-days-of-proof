# 30 Days of Proof

A 30-day challenge to learn **formal verification** by doing it: writing specifications for programs in [Lean 4](https://lean-lang.org/) and proving, with machine-checked proofs, that the programs meet them.

> Formal verification means proving that a program matches its specification, for **every** input, not just the ones we test.

The challenge started with small functions (absolute value, maximum, sums of lists) and moved on to **famous algorithms**: Euclid's GCD, binary search, insertion sort, merge sort, quicksort, Kadane's algorithm, heapify and heap sort. Every one of them is verified against a full spec, and `lake build` checks every proof.

## The method

The skill that matters most is **stating and reading specs**: saying precisely what an algorithm must do, and judging whether a spec says the right thing. Lean is too large to learn from the ground up before verifying anything interesting, so for the algorithms I work **top-down**:

1. **State the spec precisely in English.** What must be true of the result, for every input?
2. **Get a complete verification** (code, Lean spec, invariant lemmas, proofs), using AI to write the Lean.
3. **Compile it** until Lean accepts it with no `sorry`.
4. **Work backwards** through it: explain the spec, the measure (why it stops) and the invariant (why it's right) in my own words, and fill the gaps that this exposes.
5. **Check the spec against wrong functions.** If a wrong function would still pass, the spec is too weak.

For the early, small functions, each theorem is proved twice: a version ending in `_auto` uses automation (`grind`, `fun_induction`), and a version ending in `_manual` builds the proof step by step with individual tactics. The algorithm files don't follow this convention.

Every algorithm file starts with a comment giving its **spec in English**, its **measure** and its **invariant**.

## What's in this repo

All files live in [`LeanPlayground/`](LeanPlayground). The proofs use core Lean only, with no Mathlib. Everything below is ✅ verified: it compiles with no `sorry`.

### Foundations: small functions

| File | Function | Spec |
|---|---|---|
| [`MyAbs.lean`](LeanPlayground/MyAbs.lean) | Absolute value | non-negative, and equal to `n` or `-n` (`_auto` and `_manual`) |
| [`MyMax.lean`](LeanPlayground/MyMax.lean) | Larger of two integers | returns `a` when `b ≤ a`, `b` when `a ≤ b` (`_auto` and `_manual`) |
| [`MaxOfList.lean`](LeanPlayground/MaxOfList.lean) | Largest value of a list (`foldl`) | `none` exactly for `[]`; the result is in the list and ≥ every element (`_auto` and `_manual`) |
| [`SumOfList.lean`](LeanPlayground/SumOfList.lean) | Sum of a list (`foldl`) | sum of `[]` is 0; adding `x` in front adds `x`; equals a recursive reference sum (`_auto` and `_manual`) |
| [`ListLength.lean`](LeanPlayground/ListLength.lean) | Length of a list (`foldl`) | length of `[]` is 0; adding an element adds 1; equals `List.length` (`_auto` and `_manual`) |
| [`ListContains.lean`](LeanPlayground/ListContains.lean) | Whether a list contains an integer | `listContains l n = true ↔ n ∈ l` (`_auto` and `_manual`) |

### Famous algorithms, from simple to complex

| # | File | Algorithm | Spec | Measure (why it stops) | Invariant (why it's right) |
|---|---|---|---|---|---|
| 1 | [`LinearSearch.lean`](LeanPlayground/LinearSearch.lean) | Linear search | found → correct index, and the first one; not found → not in the list | list length | — |
| 2 | [`EuclidGcd.lean`](LeanPlayground/EuclidGcd.lean) | Euclid's GCD | divides both inputs, and every common divisor divides it; equals `Nat.gcd` | `b` (`a % b < b`) | `(a, b)` and `(b, a % b)` have the same common divisors |
| 3 | [`FastPow.lean`](LeanPlayground/FastPow.lean) | Fast exponentiation | `fastPow b e = b ^ e` | `exp` (halves) | `result * base ^ exp` never changes |
| 4 | [`IntSqrt.lean`](LeanPlayground/IntSqrt.lean) | Integer square root | `r * r ≤ n < (r + 1) * (r + 1)` | `hi - lo` | the answer lies in `[lo, hi)` |
| 5 | [`InsertionSort.lean`](LeanPlayground/InsertionSort.lean) | Insertion sort | sorted, and a permutation of the input | list length | inserting into a sorted list keeps it sorted |
| 6 | [`BinarySearch.lean`](LeanPlayground/BinarySearch.lean) | Binary search | on a sorted array: found → `arr[i] = x`; not found → `x` is not in the array | `hi - lo` | if `x` is in the array, it lies in `[lo, hi)` |
| 7 | [`MergeSort.lean`](LeanPlayground/MergeSort.lean) | Merge sort | sorted, and a permutation of the input | list length | merging two sorted lists gives a sorted list |
| 8 | [`QuickSort.lean`](LeanPlayground/QuickSort.lean) | Quicksort | sorted, and a permutation of the input | list length | left part < pivot ≤ right part |
| 9 | [`Kadane.lean`](LeanPlayground/Kadane.lean) | Maximum subarray (Kadane) | the result is the sum of some non-empty contiguous part, and no such part has a larger sum | list length | `cur` = best part ending here, `best` = best part so far |
| 10 | [`Heapify.lean`](LeanPlayground/Heapify.lean) | Heapify (sift-down) | permutation; if every node except `i` is fine, the result is a heap | `n - i` | every node except `i` is fine, and `i`'s children are ≤ `i`'s parent |
| 11 | [`HeapSort.lean`](LeanPlayground/HeapSort.lean) | Heap sort | sorted, and a permutation of the input | heap size | heap part / sorted part, heap part ≤ sorted part |

### Example: the spec of `maxOfList`

`maxOfList` returns `none` for an empty list and `some m`, where `m` is the largest value, otherwise. Its spec has three parts, and each one rules out a different wrong function:

| Proposition | Rules out |
|---|---|
| `maxOfList l = none ↔ l = []` | a function that never returns an answer |
| `maxOfList l = some m → m ∈ l` | a function that invents a number not in the list |
| `maxOfList l = some m → ∀ y ∈ l, y ≤ m` | a function that returns the wrong element, such as the first one |

Drop any one of them and a wrong function passes. The sorting algorithms follow the same idea with two parts: **sorted** alone is passed by `fun _ => []`, and **permutation** alone is passed by `fun l => l`.

## The 30-day plan

### Week 1: Foundations
- [x] `myAbs`: first complete spec and proof
- [x] `myMax`: specs with conditions (`b ≤ a → ...`)
- [x] `maxOfList` with `foldl`: a three-part spec, helper lemmas and induction

### Week 2: Lists and loops
- [x] `listLength` with `foldl`: spec for `[]` and `x :: xs`, and a loop invariant (walking from `n` gives `n` plus the walk from `0`)
- [x] `sumOfListFoldl`: spec for `[]` and `x :: xs`, and a loop invariant (starting from `a + b` gives the walk from `a`, plus `b`)
- [x] `listContains`: `listContains l n = true ↔ n ∈ l`, connecting a `Bool` computation to a `Prop`

### Week 3: Famous algorithms
- [x] Linear search, Euclid's GCD, fast exponentiation, integer square root
- [x] `insertionSort`: the output is sorted **and** is a permutation of the input
- [x] Binary search: soundness ("if it returns an index, the target is there") and completeness ("if it returns nothing, the target isn't there")
- [x] Merge sort and quicksort
- [x] Maximum subarray (Kadane's algorithm): a two-part loop invariant
- [x] Heapify and heap sort

### Week 4: Consolidate and share
- [x] Add a comment to every algorithm file with its spec, measure and invariant
- [x] Write up what each proof needed (below)
- [ ] Turn the findings into articles

## What the proofs needed

- **Termination.** Functions that recurse on a piece of the input (`n` from `n + 1`, `xs` from `x :: xs`) are accepted with no extra work (*structural recursion*). Functions that recurse on a calculated value (`n - 1`, `a % b`, `exp / 2`, half of a list) need a *measure*: a natural number that gets smaller at every call, given with `termination_by`, and a proof that it does, given with `decreasing_by` (often `omega`). `omega` can't prove `a % b < b`, because the divisor is a variable; that needs the library fact `Nat.mod_lt`.
- **Loop invariants become lemmas about every state of the loop.** For a function with an accumulator, the lemma must hold for **every** value of the accumulator, because the accumulator changes at each step (`fastPowGo_invariant`, `isqrtGo_invariant`, `kadaneGo_correct`).
- **`fun_induction` gives the induction hypothesis in the shape of the function**, including for calls like `exp / 2` or `hi - lo` that plain `induction` can't handle.
- **`grind` often doesn't find the right instance of a lemma** when the start value changes, as with `max x y`. Giving the exact fact with `have` fixes it.
- **Sorting specs have two parts**, and the "same elements" part is a permutation (`List.Perm`, `Array.Perm`). Membership facts come for free from it (`Perm.mem_iff`).
- **Array proofs reduce to index arithmetic.** For heaps, the key fact is what a swap does to each position (`swap_getElem!`), after which `grind` and `omega` handle the cases.

## Lessons so far

- **A spec is only as good as its weakest part.** Asking "what wrong function would pass this?" is the most useful habit in verification.
- **"If … then …" specs can be satisfied by doing nothing.** A function that never returns `some m` passes every `maxOfList l = some m → ...` claim vacuously. A spec needs a part that forces an answer.
- **Proving a loop needs a claim about every state of the loop.** The invariant is that claim, and stating it is the human part of the work.
- **Automation does the routine steps. Breaking the problem down is still my job.** `grind` closes most goals once the right helper lemma and induction are in place.
- **Work top-down.** Starting from a complete verification and working backwards teaches faster than building up from syntax.

## Building

You need [Lean 4](https://lean-lang.org/), installed with `elan`. This project uses Lean **4.33.1**, set in [`lean-toolchain`](lean-toolchain).

```bash
lake build                 # builds the project and checks every proof
lake exe lean_playground   # runs each verified function on an example
```

If `lake build` succeeds, every proof in the repo has been checked by Lean. The GitHub Actions workflow runs the same build on every push.

## Resources

- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)
- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)
