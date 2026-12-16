import ab.Pack15

namespace Erdos939.Pack15
structure Group where
  low : Nat
  high : Nat
  g : Nat
  xs : List Nat
  yy : List (List Nat)

def slot (q : Group) (y : Nat) :=
  Nat.ble q.low y && Nat.blt y q.high && Nat.beq (Nat.gcd y 15) q.g

def keep (q : Group) (x : Nat) :=
  Nat.blt (Nat.add x x) q.high && Nat.beq (Nat.gcd x q.g) 1

def trimmed (x : Nat) := Nat.blt x 73786976294838206464

def matched (xs ys : List Nat) (q : Group) : Bool :=
  (xs.filter (keep q) == q.xs) && (ys.filter (slot q) == q.yy.flatten)

def covers (ys : List Nat) (qs : List Group) : Bool :=
  ys.all fun y => Nat.blt y 147573952589676412928 && qs.any fun q => slot q y

def Ready (xs ys : List Nat) (q : Group) :=
  matched xs ys q = true ∧ ∀ l ∈ q.yy, safe q.xs l = true

theorem on_group {xs ys : List Nat} {q : Group}
    (r : Ready xs ys q) {x y : Nat} (hx : x ∈ xs) (hy : y ∈ ys)
    (hslot : slot q y = true) (lt : 2*x<y) (co : x.Coprime y) :
    Strip.possible (y-x) = false := by
  obtain ⟨ok,checks⟩ := r
  obtain ⟨hx',hy'⟩ := (Bool.and_eq_true ..).mp ok
  have hkeep : keep q x = true := by
    simp only [slot,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at hslot
    obtain ⟨⟨_,hi⟩,hg⟩ := hslot
    have gd : q.g ∣ y := hg ▸ Nat.gcd_dvd_left y 15
    have eq := Nat.eq_one_of_dvd_coprimes co (Nat.gcd_dvd_left x q.g)
        ((Nat.gcd_dvd_right x q.g).trans gd)
    exact (Bool.and_eq_true ..).mpr ⟨Nat.blt_eq.mpr (show x+x < q.high by omega),Nat.beq_eq.mpr eq⟩
  have ha : x ∈ q.xs := by rw [← beq_iff_eq.mp hx']; exact List.mem_filter.mpr ⟨hx,hkeep⟩
  have hb : y ∈ q.yy.flatten := by rw [← beq_iff_eq.mp hy']; exact List.mem_filter.mpr ⟨hy,hslot⟩
  obtain ⟨l,hl,ly⟩ := List.mem_flatten.mp hb
  have proof := List.all_eq_true.mp (List.all_eq_true.mp (checks l hl) y ly) x ha
  have hh : Nat.blt (Nat.add x x) y = true := Nat.blt_eq.mpr (show x+x < y by omega)
  rw [pair,hh,Nat.beq_eq.mpr co.gcd_eq_one] at proof
  simpa using proof

theorem joined {xs ys : List Nat} {qs : List Group}
    (cover : covers ys qs = true) (done : ∀ q ∈ qs, Ready xs ys q)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ ys)
    (lt : 2*x<y) (co : x.Coprime y) : Strip.possible (y-x) = false := by
  obtain ⟨_,any⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp cover y hy)
  obtain ⟨q,hq,hslot⟩ := List.any_eq_true.mp any
  exact on_group (done q hq) hx hy hslot lt co

#print axioms joined
end Erdos939.Pack15
