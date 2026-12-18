def sumOfListFoldl (l : List Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => xs.foldl Int.add x


theorem sumOfListFoldl_nil_auto : sumOfListFoldl [] = 0 := by
  grind [sumOfListFoldl]


theorem foldl_add_start_auto : ∀ (ys : List Int) (a b : Int),
    ys.foldl Int.add (a + b) = ys.foldl Int.add a + b := by
  intro ys
  induction ys <;> grind


theorem sumOfListFoldl_cons_auto : ∀ (xs : List Int) (x : Int),
    sumOfListFoldl (x :: xs) = sumOfListFoldl xs + x := by
  intro xs x
  cases xs with
  | nil => grind [sumOfListFoldl]
  | cons head tail =>
    have h_start := foldl_add_start_auto tail head x
    have h_add : Int.add x head = x + head := rfl
    grind [sumOfListFoldl]


/-
Spec in English:
  1. The sum of the empty list is 0.
  2. Adding an element `x` to the front of a list adds `x` to the sum.
  Together, these pin down the sum of every list. As a check, we also prove
  that `sumOfListFoldl` gives the same answer as the simple recursive
  reference `sumRec`.

Loop invariant (`foldl_add_start`): starting the walk from `a + b` gives the
walk from `a`, plus `b`. The start value changes at every step, so the lemma
has to hold for every start value.
-/

theorem sumOfListFoldl_nil_manual : sumOfListFoldl [] = 0 := by
  rfl

theorem foldl_add_start_manual : ∀ (ys : List Int) (a b : Int),
    ys.foldl Int.add (a + b) = ys.foldl Int.add a + b := by
  intro ys
  induction ys with
  | nil =>
    intro a b
    rfl
  | cons y ys ih =>
    intro a b
    show ys.foldl Int.add (a + b + y) = ys.foldl Int.add (a + y) + b
    have h : a + b + y = (a + y) + b := by omega
    rw [h]
    exact ih (a + y) b

theorem sumOfListFoldl_cons_manual : ∀ (xs : List Int) (x : Int),
    sumOfListFoldl (x :: xs) = sumOfListFoldl xs + x := by
  intro xs x
  cases xs with
  | nil =>
    show x = 0 + x
    omega
  | cons head tail =>
    show tail.foldl Int.add (x + head) = tail.foldl Int.add head + x
    have h : x + head = head + x := by omega
    rw [h]
    exact foldl_add_start_manual tail head x

-- Reference implementation: the obvious recursive sum.
def sumRec (l : List Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => x + sumRec xs

theorem sumOfListFoldl_eq_sumRec_auto : ∀ (l : List Int), sumOfListFoldl l = sumRec l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h := sumOfListFoldl_cons_auto xs x
    grind [sumRec]

theorem sumOfListFoldl_eq_sumRec_manual : ∀ (l : List Int), sumOfListFoldl l = sumRec l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOfListFoldl_cons_manual, ih]
    show sumRec xs + x = x + sumRec xs
    omega

#eval sumOfListFoldl [3, -7, 9, 4]   -- 9
