import Init
namespace Erdos939.Folded

def selected (limit : Nat) (fit : Nat → Bool) (v : Nat) := !(Nat.blt v limit) || fit v
def bounded (limit : Nat) (run : Nat → Bool) (v : Nat) := Nat.blt v limit && run v
def high (run : Nat → Bool) (x : Nat) := Nat.blt x 9444732965739290427392 || run x

def Tested (f : Nat → Bool) (l : List Nat) := ∀ x ∈ l, f x = true
theorem step {f : Nat → Bool} {l : List Nat} {ls : List (List Nat)}
    (a : Tested f l) (b : Tested f ls.flatten) : Tested f (l :: ls).flatten := by
  intro v hv
  rw [List.flatten_cons,List.mem_append] at hv
  exact hv.elim (a v) (b v)
theorem last {f : Nat → Bool} : Tested f ([] : List (List Nat)).flatten := by
  intro v hv
  contradiction
theorem fromAll {f : Nat → Bool} {l : List Nat} (h : l.all f = true) : Tested f l :=
  List.all_eq_true.mp h
theorem matchList {f : Nat → Bool} {l : List Nat} {ls : List (List Nat)}
    (eq : (l == ls.flatten) = true) (a : Tested f ls.flatten) : Tested f l :=
  (beq_iff_eq.mp eq).symm ▸ a
end Erdos939.Folded
