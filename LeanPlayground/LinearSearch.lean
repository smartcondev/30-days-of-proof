/-
# Linear search

Spec in English (for a list `l` and a target `x`):
  1. Sound:    if `linearSearch l x` returns `some i`, then `i` is a valid
               index and `l[i] = x`.
  2. First:    in that case, no earlier index holds `x`
               (it finds the first occurrence).
  3. Complete: if it returns `none`, then `x` is not in the list.
  Part 3 rules out a function that always returns `none`; part 1 rules out
  one that returns a wrong index; part 2 rules out one that returns a later
  occurrence.

Why it stops: structural recursion on the list.
-/

def linearSearch (l : List Int) (x : Int) : Option Nat :=
  match l with
  | [] => none
  | y :: ys => if y = x then some 0 else (linearSearch ys x).map (· + 1)

#eval linearSearch [5, 3, 9, 3] 3    -- some 1
#eval linearSearch [5, 3, 9, 3] 7    -- none

theorem linearSearch_sound : ∀ (l : List Int) (x : Int) (i : Nat),
    linearSearch l x = some i → ∃ h : i < l.length, l[i] = x := by
  intro l x
  induction l with
  | nil => intro i h; simp [linearSearch] at h
  | cons y ys ih =>
    intro i h
    unfold linearSearch at h
    split at h
    · simp at h
      subst h
      grind
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨hlt, heq⟩ := ih j hj
      exact ⟨by simp; omega, by simpa using heq⟩

theorem linearSearch_first : ∀ (l : List Int) (x : Int) (i : Nat),
    linearSearch l x = some i → ∀ (j : Nat) (hj : j < l.length), j < i → l[j] ≠ x := by
  intro l x
  induction l with
  | nil => intro i h; simp [linearSearch] at h
  | cons y ys ih =>
    intro i h j hj hji
    unfold linearSearch at h
    split at h
    · simp at h
      omega
    · rename_i hyx
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      cases j with
      | zero => simpa using hyx
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih k hk j (by simp at hj; omega) (by omega)

theorem linearSearch_complete : ∀ (l : List Int) (x : Int),
    linearSearch l x = none → x ∉ l := by
  intro l x
  induction l with
  | nil => intro _; simp
  | cons y ys ih =>
    intro h
    unfold linearSearch at h
    split at h
    · simp at h
    · rename_i hyx
      simp only [Option.map_eq_none_iff] at h
      have := ih h
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hyx e.symm, this⟩

theorem linearSearch_spec : ∀ (l : List Int) (x : Int),
    (∀ i, linearSearch l x = some i →
      (∃ h : i < l.length, l[i] = x) ∧ (∀ (j : Nat) (hj : j < l.length), j < i → l[j] ≠ x)) ∧
    (linearSearch l x = none → x ∉ l) := by
  intro l x
  exact ⟨fun i h => ⟨linearSearch_sound l x i h, linearSearch_first l x i h⟩,
    linearSearch_complete l x⟩
