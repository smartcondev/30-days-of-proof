/-
# Integer square root (by binary search on the answer)

Spec in English:
  `isqrt n` returns the largest `r` with `r * r ≤ n`. Equivalently:
    `r * r ≤ n`  and  `n < (r + 1) * (r + 1)`.
  The first part alone is passed by `fun _ => 0`; the second part is what
  forces the answer to be the largest one.

Measure (why it stops): `hi - lo`, the size of the search range.

Invariant (why it's right): the answer always lies in [lo, hi), that is,
  `lo * lo ≤ n` and `n < hi * hi`. At the start lo = 0 and hi = n + 1.
  When the range has only one number left (hi = lo + 1), the invariant
  says exactly `lo * lo ≤ n < (lo + 1) * (lo + 1)`.
-/

def isqrtGo (n lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then isqrtGo n mid hi else isqrtGo n lo mid
  else lo
termination_by hi - lo

def isqrt (n : Nat) : Nat := isqrtGo n 0 (n + 1)

#eval isqrt 0      -- 0
#eval isqrt 15     -- 3
#eval isqrt 16     -- 4
#eval isqrt 1000   -- 31

theorem isqrtGo_invariant : ∀ (n lo hi : Nat),
    lo * lo ≤ n → n < hi * hi → lo < hi →
    isqrtGo n lo hi * isqrtGo n lo hi ≤ n ∧ n < (isqrtGo n lo hi + 1) * (isqrtGo n lo hi + 1) := by
  intro n lo hi
  fun_induction isqrtGo n lo hi with
  | case1 lo hi h mid hmid ih =>
    -- mid * mid ≤ n: the answer is in [mid, hi)
    intro _ hhi _
    exact ih hmid hhi (by omega)
  | case2 lo hi h mid hmid ih =>
    -- n < mid * mid: the answer is in [lo, mid)
    intro hlo _ _
    exact ih hlo (by omega) (by omega)
  | case3 lo hi h =>
    -- only one candidate left: hi = lo + 1
    intro hlo hhi hlt
    have : hi = lo + 1 := by omega
    subst this
    exact ⟨hlo, hhi⟩

theorem isqrt_spec : ∀ (n : Nat), isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  intro n
  apply isqrtGo_invariant
  · simp
  · -- n < (n + 1) * (n + 1)
    have : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (by omega)
    omega
  · omega
