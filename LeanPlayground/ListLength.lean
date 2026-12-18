
def listLength (l : List Int) : Nat :=
  match l with
  | [] => 0
  | _ :: xs => xs.foldl (fun (count : Nat) (_ : Int) => count + 1) 1

/-
What we expect from above code:
1. For empty list, it should return 0. => listLength [] = 0
2. For every non-empty list, it should return the number of elements list has
 = ∀ (xs : List Int) (x : Int), listLength (x :: xs) = listLength xs + 1


-/











/-
Here is what we expect from above code:
1. For an empty list, it should always return 0. ( listLenth []= 0)
2. For every non-empty list, it should length of list
=> ∀ (xs : List Int) ( x : Int), lisLength (x :: xs) = listLength xs + 1

x = 9
xs = [8, 7, 6]
[9, 8, 7, 6] = 9 :: [8, 7, 6]
length of [9, 8, 7, 6] = (lenth of [8, 7, 6] ) + 1
length of (x::xs) = length of xs + 1


-/

theorem listLength_nil : listLength [] = 0 := by
  grind [listLength]

theorem listLength_walk : ∀ (xs : List Int) (n : Nat),
    xs.foldl (fun (count : Nat) (_ : Int) => count + 1) n
      = n + xs.foldl (fun (count : Nat) (_ : Int) => count + 1) 0 := by
  intro xs
  induction xs <;> grind

theorem listLength_cons : ∀ (xs : List Int) ( x : Int), listLength (x :: xs) = listLength xs + 1 := by
  intro xs x
  cases xs <;> grind [listLength, listLength_walk]


  /-
Goal: listLength (x :: xs) = listLength xs + 1

Now suppose: x = 9, xs = [8, 7, 6]
  The left side:  listLength (9 :: [8, 7, 6]) = listLength [9, 8, 7, 6]
  The right side: listLength [8, 7, 6] + 1

Remember how listLength works on a non-empty list: it skips the first
element, starts counting at 1, and walks through the rest, adding 1 for
each element.

On the left side, the walk takes place on [8, 7, 6], starting at 1.
On the right side, the walk takes place on [7, 6], starting at 1, then we add 1.

  LHS => 1 (skip the 9) => 8 (2) => 7 (3) => 6 (4)
  RHS => 1 (skip the 8) => 7 (2) => 6 (3), then 3 + 1 = 4


[7, 6] (n) => n + 1
[ 7, 6] 0 =>

Both sides give 4, so the claim holds for this list. But grind doesn't have
real numbers. It only has x and xs, so it has to see WHY the two sides are
always equal.

That's hard, because the two walks look different: the left side walks
through [8, 7, 6], and the right side walks through [7, 6]. It's hard to
compare two walks through different lists.

So our first job is to get both walks onto the same list. We can do that by
letting the left walk take one step.

Step 1: make both walks go through the same list.
After its first step, the LHS has counted the 8. It is at 2, with [7, 6] left.
So:
  LHS = walkthrough [7, 6] starting at 2
  RHS = walkthrough [7, 6] starting at 1, then + 1

Now the only difference is where the walks start.

Step 2: see how the starting value affects the walk.
Walk through [7, 6] from different starting values:

  walkthrough [7, 6] 0   => 0 => 7 (1) => 6 (2)     = 2
  walkthrough [7, 6] 1   => 1 => 7 (2) => 6 (3)     = 3
  walkthrough [7, 6] 2   => 2 => 7 (3) => 6 (4)     = 4
  walkthrough [7, 6] 10  => 10 => 7 (11) => 6 (12)  = 12

Every walk adds exactly 2, one for each element. Starting higher just ends
higher by the same amount:

  walkthrough [7, 6] n = walkthrough [7, 6] 0 + n

This is true for every list, not just [7, 6], and every starting value n.
It's our loop invariant.

Step 3: use it to close the goal.
  LHS = walkthrough [7, 6] 2       = walkthrough [7, 6] 0 + 2
  RHS = walkthrough [7, 6] 1 + 1   = (walkthrough [7, 6] 0 + 1) + 1
                                   = walkthrough [7, 6] 0 + 2

Both sides are "the walk from 0, plus 2", so they are equal.

This is exactly what grind can't see by itself. So we state the invariant as
a lemma, prove it once, and pass it to grind:

```
theorem listLength_walk : ∀ (xs : List Int) (n : Nat),
    xs.foldl (fun (count : Nat) (_ : Int) => count + 1) n
      = n + xs.foldl (fun (count : Nat) (_ : Int) => count + 1) 0 := by
  intro xs
  induction xs <;> grind
```
-/


-- ========= Manual proofs ===============

theorem listLength_nil_manual : listLength [] = 0 := by
  rfl

theorem listLength_walk_manual : ∀ (xs : List Int) (n : Nat),
    xs.foldl (fun (count : Nat) (_ : Int) => count + 1) n
      = n + xs.foldl (fun (count : Nat) (_ : Int) => count + 1) 0 := by
  intro xs
  induction xs with
  | nil =>
    intro n
    rfl
  | cons y ys ih =>
    intro n
    -- one step of the walk: the count goes up by 1
    show ys.foldl (fun (count : Nat) (_ : Int) => count + 1) (n + 1)
      = n + ys.foldl (fun (count : Nat) (_ : Int) => count + 1) (0 + 1)
    have h1 := ih (n + 1)
    have h2 := ih (0 + 1)
    omega

theorem listLength_cons_manual : ∀ (xs : List Int) (x : Int),
    listLength (x :: xs) = listLength xs + 1 := by
  intro xs x
  cases xs with
  | nil => rfl
  | cons y ys =>
    show ys.foldl (fun (count : Nat) (_ : Int) => count + 1) (1 + 1)
      = ys.foldl (fun (count : Nat) (_ : Int) => count + 1) 1 + 1
    have h1 := listLength_walk_manual ys (1 + 1)
    have h2 := listLength_walk_manual ys 1
    omega

-- As a final check: `listLength` agrees with Lean's own `List.length`.
theorem listLength_eq_length : ∀ (l : List Int), listLength l = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listLength_cons_manual, ih]
    rfl

#eval listLength [9, 8, 7, 6]   -- 4
