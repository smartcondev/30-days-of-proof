/-
# Maximum subarray sum (Kadane's algorithm)

Spec in English (for a non-empty list `l`):
  `kadane l` is the largest sum of a non-empty contiguous part of `l`:
    1. some non-empty contiguous part of `l` has exactly this sum, and
    2. no non-empty contiguous part of `l` has a larger sum.
  Part 2 alone is passed by a huge number; part 1 alone by the sum of any
  part, such as the first element.

"Contiguous part" (`IsSubarray s l`): `s` is non-empty and
  `l = pre ++ s ++ suf` for some lists `pre` and `suf`.

The algorithm walks through the list once, keeping two numbers:
  * `cur`:  the best sum of a part that ends at the current element;
  * `best`: the best sum of any part seen so far.
  For a new element x:  cur := max x (cur + x),  best := max best cur.

Why it stops: structural recursion on the list.

Invariant (`KInv p cur best`), after processing the prefix `p`:
  * `cur` is the largest sum of a non-empty part that ends at the end of `p`;
  * `best` is the largest sum of any non-empty part of `p`.
  Each of the two is stated as "achieved by some part" and "no part is
  larger". The key facts for one step (`suffix_snoc`, `subarray_snoc`):
  * a part ending at the new element x is either [x] alone, or a part
    ending at the end of `p`, followed by x;
  * a part of p ++ [x] is either a part of p, or ends at x.

Uses `List.sum` from core Lean.
-/

def kadaneGo : List Int → Int → Int → Int
  | [], _, best => best
  | x :: xs, cur, best =>
    let cur' := max x (cur + x)
    kadaneGo xs cur' (max best cur')

def kadane : List Int → Int
  | [] => 0
  | x :: xs => kadaneGo xs x x

#eval kadane [-2, 1, -3, 4, -1, 2, 1, -5, 4]   -- 6, from [4, -1, 2, 1]

def IsSuffix (s p : List Int) : Prop := s ≠ [] ∧ ∃ pre, pre ++ s = p
def IsSubarray (s p : List Int) : Prop := s ≠ [] ∧ ∃ pre suf, pre ++ s ++ suf = p

theorem suffix_snoc (s p : List Int) (x : Int) :
    IsSuffix s (p ++ [x]) ↔ s = [x] ∨ ∃ t, IsSuffix t p ∧ s = t ++ [x] := by
  constructor
  · rintro ⟨hne, pre, hpre⟩
    rcases List.eq_nil_or_concat s with h | ⟨t, b, rfl⟩
    · exact absurd h hne
    · rw [List.concat_eq_append] at hne hpre ⊢
      rw [← List.append_assoc] at hpre
      have hb := List.append_inj' hpre rfl
      obtain ⟨h1, h2⟩ := hb
      simp at h2
      subst h2
      by_cases ht : t = []
      · left; simp [ht]
      · right; exact ⟨t, ⟨ht, pre, h1⟩, rfl⟩
  · rintro (rfl | ⟨t, ⟨_, pre, hpre⟩, rfl⟩)
    · exact ⟨by simp, p, rfl⟩
    · exact ⟨by simp, pre, by rw [← List.append_assoc, hpre]⟩

theorem subarray_snoc (s p : List Int) (x : Int) :
    IsSubarray s (p ++ [x]) ↔ IsSubarray s p ∨ IsSuffix s (p ++ [x]) := by
  constructor
  · rintro ⟨hne, pre, suf, h⟩
    rcases List.eq_nil_or_concat suf with hs | ⟨suf', b, rfl⟩
    · subst hs
      right
      exact ⟨hne, pre, by simpa using h⟩
    · left
      rw [List.concat_eq_append, ← List.append_assoc] at h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      exact ⟨hne, pre, suf', h1⟩
  · rintro (⟨hne, pre, suf, h⟩ | ⟨hne, pre, h⟩)
    · exact ⟨hne, pre, suf ++ [x], by rw [← h]; simp⟩
    · exact ⟨hne, pre, [], by simpa using h⟩

/-- The invariant after processing the prefix `p`:
  `cur` is the best sum of a non-empty subarray ending at the end of `p`,
  `best` is the best sum of any non-empty subarray of `p`. -/
def KInv (p : List Int) (cur best : Int) : Prop :=
  (∃ s, IsSuffix s p ∧ s.sum = cur) ∧ (∀ s, IsSuffix s p → s.sum ≤ cur) ∧
  (∃ s, IsSubarray s p ∧ s.sum = best) ∧ (∀ s, IsSubarray s p → s.sum ≤ best)

theorem inv_step (p : List Int) (x cur best : Int) (h : KInv p cur best) :
    KInv (p ++ [x]) (max x (cur + x)) (max best (max x (cur + x))) := by
  obtain ⟨⟨sc, hsc, hsc_sum⟩, hcur, ⟨sb, hsb, hsb_sum⟩, hbest⟩ := h
  have hcur' : (∃ s, IsSuffix s (p ++ [x]) ∧ s.sum = max x (cur + x)) := by
    by_cases hc : x ≤ cur + x
    · refine ⟨sc ++ [x], (suffix_snoc _ _ _).mpr (Or.inr ⟨sc, hsc, rfl⟩), ?_⟩
      simp [List.sum_append, hsc_sum]; omega
    · refine ⟨[x], (suffix_snoc _ _ _).mpr (Or.inl rfl), ?_⟩
      simp; omega
  have hcur_le : ∀ s, IsSuffix s (p ++ [x]) → s.sum ≤ max x (cur + x) := by
    intro s hs
    rcases (suffix_snoc _ _ _).mp hs with rfl | ⟨t, ht, rfl⟩
    · simp; omega
    · have := hcur t ht
      simp [List.sum_append]; omega
  refine ⟨hcur', hcur_le, ?_, ?_⟩
  · by_cases hb : best ≤ max x (cur + x)
    · obtain ⟨s, hs, hsum⟩ := hcur'
      exact ⟨s, (subarray_snoc _ _ _).mpr (Or.inr hs), by omega⟩
    · exact ⟨sb, (subarray_snoc _ _ _).mpr (Or.inl hsb), by omega⟩
  · intro s hs
    rcases (subarray_snoc _ _ _).mp hs with hs | hs
    · have := hbest s hs; omega
    · have := hcur_le s hs; omega

theorem kadaneGo_correct : ∀ (xs p : List Int) (cur best : Int), KInv p cur best →
    (∃ s, IsSubarray s (p ++ xs) ∧ s.sum = kadaneGo xs cur best) ∧
    (∀ s, IsSubarray s (p ++ xs) → s.sum ≤ kadaneGo xs cur best) := by
  intro xs
  induction xs with
  | nil =>
    intro p cur best h
    simp only [List.append_nil, kadaneGo]
    exact ⟨h.2.2.1, h.2.2.2⟩
  | cons x xs ih =>
    intro p cur best h
    have := ih (p ++ [x]) _ _ (inv_step p x cur best h)
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

theorem singleton_suffix (s : List Int) (x : Int) : IsSuffix s [x] ↔ s = [x] := by
  have := suffix_snoc s [] x
  simp only [List.nil_append] at this
  rw [this]
  constructor
  · rintro (h | ⟨t, ⟨ht, pre, hp⟩, _⟩)
    · exact h
    · simp at hp; exact absurd hp.2 ht
  · intro h; exact Or.inl h

theorem inv_start (x : Int) : KInv [x] x x := by
  have hsub : ∀ s, IsSubarray s [x] ↔ s = [x] := by
    intro s
    have := subarray_snoc s [] x
    simp only [List.nil_append] at this
    rw [this, singleton_suffix]
    constructor
    · rintro (⟨hne, pre, suf, h⟩ | h)
      · simp at h
        exact absurd h.2.1 hne
      · exact h
    · intro h; exact Or.inr h
  refine ⟨⟨[x], (singleton_suffix _ _).mpr rfl, by simp⟩, ?_, ⟨[x], (hsub _).mpr rfl, by simp⟩, ?_⟩
  · intro s hs; rw [(singleton_suffix _ _).mp hs]; simp
  · intro s hs; rw [(hsub _).mp hs]; simp

theorem kadane_spec : ∀ (l : List Int), l ≠ [] →
    (∃ s, IsSubarray s l ∧ s.sum = kadane l) ∧ (∀ s, IsSubarray s l → s.sum ≤ kadane l) := by
  intro l hl
  match l, hl with
  | x :: xs, _ =>
    have := kadaneGo_correct xs [x] x x (inv_start x)
    simpa [kadane] using this
