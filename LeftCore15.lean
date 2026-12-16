import ab.Pack15
namespace Erdos939.Left15
open Erdos939.Pack15 (unpack)

def pair (x y : Nat) : Bool :=
  !(Nat.blt x y && Nat.blt y (Nat.add x x) && Nat.beq (Nat.gcd x y) 1 &&
    Strip.possible (Nat.sub y x))
def safe (xs ys : List Nat) := ys.all fun y => xs.all fun x => pair x y

structure Group where
  lo : Nat
  hi : Nat
  g : Nat
  xs : List Nat
  yy : List (List Nat)

def selectY (q : Group) (y : Nat) :=
  Nat.ble q.lo y && Nat.blt y q.hi && Nat.beq (Nat.gcd y 15) q.g

def selectX (q : Group) (x : Nat) :=
  Nat.blt x q.hi && Nat.blt q.lo (Nat.add x x) && Nat.beq (Nat.gcd x q.g) 1

def small (x : Nat) := Nat.blt x 147573952589676412928

def matched (xs ys : List Nat) (q : Group) :=
  (xs.filter (selectX q) == q.xs) && (ys.filter (selectY q) == q.yy.flatten)

def covers (ys : List Nat) (qs : List Group) :=
  ys.all fun y => small y && qs.any fun q => selectY q y

def Good (q : Group) := ∀ l ∈ q.yy, safe q.xs l = true

theorem evaluate {xs ys : List Nat} {q : Group}
    (align : matched xs ys q = true) (proof : Good q)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ ys)
    (inc : selectY q y = true) (l : x<y) (h : y<2*x) (co : x.Coprime y) :
    Strip.possible (y-x) = false := by
  obtain ⟨ax,ay⟩ := (Bool.and_eq_true ..).mp align
  have keep : selectX q x = true := by
    simp only [selectY,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at inc
    obtain ⟨⟨lo,hi⟩,eq⟩ := inc
    have gd : q.g ∣ y := eq ▸ Nat.gcd_dvd_left y 15
    have cop := Nat.eq_one_of_dvd_coprimes co (Nat.gcd_dvd_left x q.g)
      ((Nat.gcd_dvd_right x q.g).trans gd)
    simp only [selectX,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]
    exact ⟨⟨l.trans hi,by change q.lo < x+x;omega⟩,cop⟩
  have a : x ∈ q.xs := by
    rw [←beq_iff_eq.mp ax]
    exact List.mem_filter.mpr ⟨hx,keep⟩
  have b : y ∈ q.yy.flatten := by
    rw [←beq_iff_eq.mp ay]
    exact List.mem_filter.mpr ⟨hy,inc⟩
  obtain ⟨w,hw,b'⟩ := List.mem_flatten.mp b
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (proof w hw) y b') x a
  rw [pair,Nat.blt_eq.mpr l,Nat.blt_eq.mpr (show y<Nat.add x x by change y<x+x;omega),Nat.beq_eq.mpr co.gcd_eq_one] at ok
  simpa using ok

#print axioms evaluate
end Erdos939.Left15
