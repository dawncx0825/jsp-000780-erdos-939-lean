import C62Masks
import C62Extra
namespace Erdos939.C62

def capC (c : Nat) : Nat :=
  if Nat.beq (Nat.mod c 128) 0 then 2^56 else
  if Nat.beq (Nat.mod c 64) 0 then 2^57 else
  if Nat.beq (Nat.mod c 32) 0 then 2^59 else 2^62

def testC (d D x : Nat) : Bool :=
  let v := x^4
  let c := v*d
  if Nat.beq (Nat.mod c 16) 0 then
    if Nat.blt (v*D) (capC c) then validC c && extraC c else true
  else true

def seg (d D start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => testC d D (start+n) && seg d D start n

def Good (d D start stop : Nat) :=
  ∀ x : Nat, start ≤ x → x < stop → testC d D x = true

theorem seg_good {d D start stop : Nat} (h : seg d D start (stop-start) = true) :
    Good d D start stop := by
  have h' : ∀ k, seg d D start k = true → ∀ x, start ≤ x → x < start+k →
      testC d D x = true := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro ok x hx lt
      rw [seg, Bool.and_eq_true] at ok
      by_cases e : x = start + k
      · exact e.symm ▸ ok.1
      exact ih ok.2 x hx (by omega)
  intro x a b
  exact h' _ h x a (by omega)

theorem combine {d D start stop mid : Nat}
    (p : Good d D start mid) (q : Good d D mid stop) : Good d D start stop := by
  intro x a b
  by_cases e : x < mid
  · exact p x a e
  · exact q x (by omega) b

def completeC (d D : Nat) :=
  ∀ x : Nat, 0 < x → x^4*D < 2^62 → testC d D x = true

theorem complete_seg {d D stop : Nat} (limit : 2^62 ≤ stop^4*D)
    (p : Good d D 1 stop) : completeC d D := by
  intro x hx le
  apply p x hx
  apply Nat.lt_of_not_le
  intro ng
  exact Nat.not_lt.mpr (Nat.le_trans limit
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ng 4))) le

abbrev GridC := List (Nat × Nat × Nat)
def allC (l : GridC) : Prop := ∀ d D s, (d,D,s) ∈ l → completeC d D

def gridC (l : GridC) : Bool :=
  l.all fun x =>
    Nat.ble (2^62) (x.2.2^4*x.2.1) && seg x.1 x.2.1 1 (x.2.2-1)

theorem grid_ok {l} (h : gridC l = true) : allC l := by
  intro d D s hm
  have he := List.all_eq_true.mp h (d,D,s) hm
  exact complete_seg (stop:=s) (Nat.ble_eq.mp ((Bool.and_eq_true ..).mp he).1)
    (seg_good ((Bool.and_eq_true ..).mp he).2)

theorem app_cert {A B : GridC} (a : allC A) (b : allC B) : allC (A++B) := by
  intro d D s hm
  rcases List.mem_append.mp hm with h|h
  · exact a _ _ _ h
  · exact b _ _ _ h

theorem one_cert {d D s : Nat} (a : completeC d D) : allC [(d,D,s)] := by
  intro i j k h
  simp only [List.mem_singleton,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact a

end Erdos939.C62
