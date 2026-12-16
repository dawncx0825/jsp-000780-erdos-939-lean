import C62Tree
import C62Extra
namespace Erdos939.C62

structure Boost where
  base : Side
  v17 : Nat
  v19 : Nat
  v23 : Nat
  v29 : Nat

def validZ (a : Boost) (y : Nat) : Bool :=
  validY a.base y &&
  a.v17.testBit (y/16%1113857) &&
  a.v19.testBit (y/16%1244899) &&
  a.v23.testBit (y/16%1506983) &&
  a.v29.testBit (y/16%1900109)

def sig2 (a : Boost) (x : Nat) :=
  sig a.base x &&&
  project 5 1113857 x a.v17 emask17 &&&
  project 5 1244899 x a.v19 emask19 &&&
  project 5 1506983 x a.v23 emask23 &&&
  project 5 1900109 x a.v29 emask29

def run (a : Boost) : List Nat → Bool
  | [] => true
  | x::xs => probe x a.base.t (Nat.mod (sig2 a x) (Nat.shiftLeft 1 65521)) && run a xs

theorem run_append (a : Boost) (xs ys : List Nat) :
    run a (xs ++ ys) = (run a xs && run a ys) := by
  induction xs with
  | nil => simp [run]
  | cons y ys ih => simp [run,ih,Bool.and_assoc]

theorem joined {a : Boost} {xs : List Nat} {k n : Nat}
    (h : run a ((xs.drop k).take n) = true)
    (h' : run a (xs.drop (k+n)) = true) : run a (xs.drop k) = true := by
  rw [← List.drop_drop] at h'
  rw [← List.take_append_drop n (xs.drop k),run_append,h,h']
  rfl

theorem firstRows {a : Boost} {xs : List Nat} (h : run a (xs.drop 0) = true) : run a xs = true := by
  simpa using h

theorem run_cons {a : Boost} {xs : List Nat} {ys : List (List Nat)}
    (h : run a xs = true) (k : run a ys.flatten = true) :
    run a (xs::ys).flatten = true := by
  rw [List.flatten_cons,run_append,h,k]
  rfl

theorem valid_cons {a : Boost} {xs : List Nat} {ys : List (List Nat)}
    (h : xs.all (validZ a) = true) (k : ys.flatten.all (validZ a) = true) :
    (xs::ys).flatten.all (validZ a) = true := by
  rw [List.flatten_cons,List.all_append,h,k]
  rfl
end Erdos939.C62
