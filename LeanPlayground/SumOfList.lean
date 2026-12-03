def sumOfListFoldl (l : List Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => xs.foldl Int.add x



theorem sumOfListFoldl_nil_auto : sumOfListFoldl [] = 0 := by
  grind [sumOfListFoldl]


theorem foldl_add_start_auto : ∀ (ys : List Int) (a b : Int), ys.foldl Int.add (a + b) = ys.foldl Int.add a + b := by
  intro ys
  induction ys <;> grind

 -- `have` adds a new fact to your list of hypotheses, so you (and grind) can use it in the rest of the proof.
theorem sumOfListFoldl_cons_auto : ∀ (xs : List Int) (x : Int), sumOfListFoldl (x :: xs) = sumOfListFoldl xs + x := by
  intro xs x
  cases xs with
  | nil => grind [sumOfListFoldl]
  | cons head tail =>
    have h_start := foldl_add_start_auto tail head x
    have h_add : Int.add x head = x + head := rfl
    grind [sumOfListFoldl]

theorem sumOfListFoldl_nil_manual : sumOfListFoldl [] = 0 := by
  unfold sumOfListFoldl
  rfl -- `simp` would also works


theorem foldl_add_start_manual : ∀ (ys : List Int) (a b : Int),
    ys.foldl Int.add (a + b) = ys.foldl Int.add a + b := by
  intro ys
  induction ys with
  | nil =>
    intro a b
    rfl -- `simp` would also work
  | cons y ys ih => sorry
