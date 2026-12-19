/-
# Algorithm 1: Euclid's GCD

Euclid's algorithm finds the greatest common divisor (GCD) of two natural
numbers `a` and `b`, using the fact that
`(a, b)` and `(b, a % b)` have exactly the same common divisors.

## Example with the pair (48, 18)

Common divisors (CDs) of (48, 18):
  48 is divisible by: 1, 2, 3, 4, 6, 8, 12, 16, 24, 48
  18 is divisible by: 1, 2, 3, 6, 9, 18

CDs of (18, 48 % 18) = CDs of (18, 12):
  18 is divisible by: 1, 2, 3, 6, 9, 18
  12 is divisible by: 1, 2, 3, 4, 6, 12

CDs of (48, 18) = {1, 2, 3, 4, 6, 8, 12, 16, 24, 48} ∩ {1, 2, 3, 6, 9, 18} = {1, 2, 3, 6}
CDs of (18, 12) = {1, 2, 3, 6, 9, 18} ∩ {1, 2, 3, 4, 6, 12}               = {1, 2, 3, 6}

Repeating the step:
  CDs of (48, 18) = CDs of (18, 12) = CDs of (12, 6) = CDs of (6, 0)

Since the common divisors are the same at every step, the greatest common
divisor is the same too. The CDs of (6, 0) are the divisors of 6, so the
answer is 6.
-/

-- Implementation of Euclid's GCD algorithm, with a formal proof of termination.
def euclidGcd (a b : Nat) : Nat :=
  if _h : b = 0 then a
  else euclidGcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

#eval euclidGcd 48 18      -- 6
#eval euclidGcd 1071 462   -- 21
#eval euclidGcd 0 0        -- 0

/-
## Spec

For every pair of natural numbers `a` and `b`, `euclidGcd a b` returns their
greatest common divisor `g`, meaning:
  1. `g` divides `a`:  `euclidGcd a b ∣ a`
  2. `g` divides `b`:  `euclidGcd a b ∣ b`
  3. every number that divides both `a` and `b` also divides `g`:
       `∀ (d : Nat), (d ∣ a ∧ d ∣ b) → d ∣ euclidGcd a b`

-/

-- The main theorem: euclidGcd meets the spec, for every input.
theorem euclidGcd_spec : ∀ (a b : Nat),
    (euclidGcd a b ∣ a) ∧ (euclidGcd a b ∣ b) ∧ (∀ d : Nat, (d ∣ a ∧ d ∣ b) → d ∣ euclidGcd a b) := by
  intro a b
  fun_induction euclidGcd a b
  · grind [Nat.dvd_refl, Nat.dvd_zero]
  · grind [Nat.dvd_mod_iff]


-- The spec is complete: only one number can meet it.
theorem gcd_spec_unique : ∀ (a b g₁ g₂ : Nat),
    ((g₁ ∣ a) ∧ (g₁ ∣ b) ∧ (∀ d : Nat, (d ∣ a ∧ d ∣ b) → d ∣ g₁)) →
    ((g₂ ∣ a) ∧ (g₂ ∣ b) ∧ (∀ d : Nat, (d ∣ a ∧ d ∣ b) → d ∣ g₂)) →
    g₁ = g₂ := by
  intro a b g₁ g₂ h₁ h₂
  -- `A ∧ B ∧ C` means `A ∧ (B ∧ C)`, so the three parts are
  -- `.left`, `.right.left` and `.right.right`.
  -- Nicer syntax: `obtain ⟨h₁a, h₁b, h₁d⟩ := h₁`
  have h₁a : g₁ ∣ a := h₁.left
  have h₁b : g₁ ∣ b := h₁.right.left
  have h₁d : ∀ d : Nat, (d ∣ a ∧ d ∣ b) → d ∣ g₁ := h₁.right.right
  -- Nicer syntax: `obtain ⟨h₂a, h₂b, h₂d⟩ := h₂`
  have h₂a : g₂ ∣ a := h₂.left
  have h₂b : g₂ ∣ b := h₂.right.left
  have h₂d : ∀ d : Nat, (d ∣ a ∧ d ∣ b) → d ∣ g₂ := h₂.right.right
  -- g₁ is a common divisor, so by g₂'s part 3, g₁ divides g₂.
  -- Nicer syntax: `h₂d g₁ ⟨h₁a, h₁b⟩`
  have hg₁g₂ : g₁ ∣ g₂ := h₂d g₁ (And.intro h₁a h₁b)
  -- g₂ is a common divisor, so by g₁'s part 3, g₂ divides g₁.
  -- Nicer syntax: `h₁d g₂ ⟨h₂a, h₂b⟩`
  have hg₂g₁ : g₂ ∣ g₁ := h₁d g₂ (And.intro h₂a h₂b)
  -- Two natural numbers that divide each other are equal.
  exact Nat.dvd_antisymm hg₁g₂ hg₂g₁


-- So euclidGcd gives the same answer as Lean's built-in Nat.gcd.
theorem euclidGcd_eq_nat_gcd : ∀ (a b : Nat), euclidGcd a b = Nat.gcd a b := by
  intro a b
  apply gcd_spec_unique a b
  · exact euclidGcd_spec a b
  · -- Nat.gcd meets the spec. The spec is `A ∧ (B ∧ C)`, so we build it
    -- with two `And.intro`s.
    -- Nicer syntax:
    --   `exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b,
    --           fun d hd => Nat.dvd_gcd hd.1 hd.2⟩`
    exact And.intro
      (Nat.gcd_dvd_left a b)
      (And.intro
        (Nat.gcd_dvd_right a b)
        (fun d hd => Nat.dvd_gcd hd.left hd.right))
