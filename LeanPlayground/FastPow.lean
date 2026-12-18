/-
# Fast exponentiation (exponentiation by squaring)

Spec in English:
  `fastPow b e` returns `b` raised to the power `e`, for every `b` and `e`.

Measure (why it stops): `exp`, which halves at every step (`exp / 2 < exp`
  when `exp ≠ 0`).

Invariant (why it's right): `result * base ^ exp` never changes.
  It starts as `1 * b ^ e`, and when `exp = 0` it is just `result`.
  Trace for `fastPow 3 5`:
    (base, exp, result) = (3, 5, 1)    → 1 * 3^5    = 243
                          (9, 2, 3)    → 3 * 9^2    = 243
                          (81, 1, 3)   → 3 * 81^1   = 243
                          (6561, 0, 243) → 243 * 1  = 243
-/

def fastPowGo (base exp result : Nat) : Nat :=
  if h : exp = 0 then result
  else if exp % 2 = 1 then fastPowGo (base * base) (exp / 2) (result * base)
  else fastPowGo (base * base) (exp / 2) result
termination_by exp
decreasing_by all_goals omega

def fastPow (b e : Nat) : Nat := fastPowGo b e 1

#eval fastPow 3 5      -- 243
#eval fastPow 2 10     -- 1024

-- The two facts about powers the algorithm is built on.
theorem pow_even : ∀ (base exp : Nat), exp % 2 = 0 →
    base ^ exp = (base * base) ^ (exp / 2) := by
  intro base exp h
  have hexp : exp = 2 * (exp / 2) := by omega
  calc base ^ exp = base ^ (2 * (exp / 2)) := by rw [← hexp]
    _ = (base ^ 2) ^ (exp / 2) := by rw [Nat.pow_mul]
    _ = (base * base) ^ (exp / 2) := by rw [Nat.pow_two]

theorem pow_odd : ∀ (base exp : Nat), exp % 2 = 1 →
    base ^ exp = (base * base) ^ (exp / 2) * base := by
  intro base exp h
  have hexp : exp = 2 * (exp / 2) + 1 := by omega
  calc base ^ exp = base ^ (2 * (exp / 2) + 1) := by rw [← hexp]
    _ = base ^ (2 * (exp / 2)) * base := by rw [Nat.pow_succ]
    _ = (base ^ 2) ^ (exp / 2) * base := by rw [Nat.pow_mul]
    _ = (base * base) ^ (exp / 2) * base := by rw [Nat.pow_two]

-- The loop invariant, stated for every state of the loop.
theorem fastPowGo_invariant : ∀ (base exp result : Nat),
    fastPowGo base exp result = result * base ^ exp := by
  intro base exp result
  fun_induction fastPowGo base exp result with
  | case1 base result =>
    -- exp = 0: the loop stops and returns result = result * base ^ 0
    simp
  | case2 base exp result h hodd ih =>
    -- odd step: result gains one factor `base`, and base ^ exp loses it
    rw [ih, pow_odd base exp hodd]
    ac_rfl
  | case3 base exp result h heven ih =>
    -- even step: base is squared and exp halved; base ^ exp is unchanged
    rw [ih, pow_even base exp (by omega)]

theorem fastPow_spec : ∀ (b e : Nat), fastPow b e = b ^ e := by
  intro b e
  unfold fastPow
  rw [fastPowGo_invariant]
  simp
