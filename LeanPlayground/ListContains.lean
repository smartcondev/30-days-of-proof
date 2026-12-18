def listContains (l : List Int) (n : Int) : Bool :=
  match l with
  | [] => false
  | x :: xs => if x = n then true else listContains xs n

/-
Spec in English:
  `listContains l n` returns `true` exactly when `n` is an element of `l`.

This connects a computation that returns a `Bool` (true/false) with a
statement (`Prop`) about the list: `n ∈ l`. The `↔` covers both directions:
  * if it says `true`, then `n` really is in the list (no false alarms);
  * if `n` is in the list, then it says `true` (it never misses one).
-/

theorem listContains_spec_auto : ∀ (l : List Int) (n : Int),
    listContains l n = true ↔ n ∈ l := by
  intro l n
  induction l <;> grind [listContains]

theorem listContains_spec_manual : ∀ (l : List Int) (n : Int),
    listContains l n = true ↔ n ∈ l := by
  intro l n
  induction l with
  | nil => simp [listContains]
  | cons x xs ih =>
    unfold listContains
    split
    · -- x = n: it returns true, and n is the head of the list
      rename_i h
      subst h
      simp
    · -- x ≠ n: the answer comes from the rest of the list
      rename_i h
      rw [ih, List.mem_cons]
      constructor
      · intro hm
        exact Or.inr hm
      · intro hm
        cases hm with
        | inl he => exact absurd he.symm h
        | inr hm => exact hm

#eval listContains [3, -7, 9, 4] 9    -- true
#eval listContains [3, -7, 9, 4] 5    -- false
