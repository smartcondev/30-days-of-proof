def myMax (a b : Int) : Int :=
  if b < a then a else b


theorem myMax_left_auto : ∀ (a b : Int), b ≤ a → myMax a b = a := by
  intro a b h
  grind [myMax]

theorem myMax_left_manual : ∀ (a b : Int), b ≤ a → myMax a b = a := by
  intro a b h
  unfold myMax
  split
  · rfl
  · omega

theorem myMax_right_auto : ∀ (a b : Int), a ≤ b → myMax a b = b := by
  intro a b h
  grind [myMax]

theorem myMax_right_manual : ∀ (a b : Int), a ≤ b → myMax a b = b := by
  intro a b h
  unfold myMax
  split
  · omega
  · rfl

theorem myMax_spec_auto : ∀ (a b : Int),
    (b ≤ a → myMax a b = a) ∧ (a ≤ b → myMax a b = b) := by
  intro a b
  grind [myMax]


theorem myMax_spec_manual : ∀ (a b : Int),
    (b ≤ a → myMax a b = a) ∧ (a ≤ b → myMax a b = b) := by
  intro a b
  constructor
  · exact myMax_left_manual a b
  · exact myMax_right_manual a b

-- Same statement as myMax_spec_manual, proved directly without the helper theorems.
theorem myMax_spec2_manual : ∀ (a b : Int),
    (b ≤ a → myMax a b = a) ∧ (a ≤ b → myMax a b = b) := by
  intro a b
  constructor
  · intro h
    unfold myMax
    split
    · rfl
    · omega
  · intro h
    unfold myMax
    split
    · omega
    · rfl
