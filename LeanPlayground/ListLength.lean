



def listLength (l : List Int) : Nat :=
  l.foldl (fun (count : Nat) (_ : Int) => count + 1) 0



theorem listLength_nil_auto : listLength [] = 0 := by
  grind [listLength]

theorem listLength_walk_auto : ∀ (xs : List Int) (n : Nat), xs.foldl (fun (count : Nat) (_ : Int) => count + 1) n = n + xs.foldl (fun (count : Nat)(_ : Int) => count + 1 ) 0 := by
  intro xs
  induction xs <;> grind


theorem listLength_cons_auto : ∀ (xs : List Int) (x : Int), listLength (x :: xs) = listLength xs + 1 := by
  intro xs x
  grind [listLength, listLength_walk_auto]
