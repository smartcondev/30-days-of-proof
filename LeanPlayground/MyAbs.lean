
def myAbs (n : Int) : Int :=
  if n < 0 then -n else n

theorem myAbs_nonneg_auto : ∀ (n : Int), myAbs n ≥ 0 := by
  intro n
  grind [myAbs]

theorem myAbs_nonneg_manual : ∀ (n : Int), myAbs n ≥ 0 := by
  intro n
  unfold myAbs
  split
  . omega
  . omega

theorem myAbs_complete_spec_auto : ∀ (n : Int), (myAbs n ≥ 0 ) ∧ (myAbs n = n ∨ myAbs n = -n) := by
  intro n
  grind [myAbs]

theorem myAbs_complete_spec_manual : ∀ (n : Int), (myAbs n ≥ 0 ) ∧ (myAbs n = n ∨ myAbs n = -n) := by
  intro n
  constructor
  . exact myAbs_nonneg_manual n
  . unfold myAbs
    split
    . right
      rfl
    . left
      rfl
