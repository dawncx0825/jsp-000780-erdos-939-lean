import Mathlib.Data.Nat.ModEq

namespace Erdos939.Large1

set_option maxHeartbeats 1500000
/-- One p by p table, laid out in adjacent rows of p bits. -/
structure Tile where
  p : Nat
  inv : Nat
  levels : Nat
  data : Nat

def row (q : Tile) (r : Nat) :=
  Nat.land (Nat.shiftRight q.data (Nat.mul r q.p)) (Nat.sub (Nat.shiftLeft 1 q.p) 1)

-- Grow from low bits to high bits in powers of two.
def extend (p v : Nat) : Nat → Nat
  | 0 => v
  | k+1 =>
    let w := extend p v k
    Nat.lor w (Nat.shiftLeft w (Nat.mul p (2^k)))

theorem extend_hit {p v : Nat} (_hp : 0 < p) (l i : Nat)
    (hi : i < p*2^l) (hv : v.testBit (i%p) = true) :
    (extend p v l).testBit i = true := by
  induction l generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at hi
    rw [Nat.mod_eq_of_lt hi] at hv
    exact hv
  | succ l ih =>
    rw [pow_succ, ← mul_assoc] at hi
    change (extend p v l ||| (extend p v l <<< (p*2^l))).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
    by_cases h : i < p*2^l
    · exact .inl (ih i h hv)
    · have e : (i-p*2^l)%p=i%p := by
        conv => rhs;rw [←Nat.sub_add_cancel (show p*2^l ≤ i by omega)]
        rw [Nat.add_mul_mod_self_left]
      right
      exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true (by omega),ih _ (by omega) (by rwa [e])⟩

def permitted (R k : Nat) (q : Tile) (j v : Nat) :=
  let y := (R*j)^4%q.p
  let e := (k*v^4)%q.p
  let x := (y+q.p-e)%q.p
  (y==0 && x==0) || (row q x).testBit j

def valid (R k w : Nat) (q : Tile) :=
  1 < q.p && (R*q.inv)%q.p == 1 && w + q.p ≤ q.p*2^q.levels &&
  (List.range q.p).all fun j => (List.range q.p).all (permitted R k q j)

def shift (q : Tile) (z : Nat) := Nat.mod (Nat.mul z q.inv) q.p

def window (q : Tile) (x z : Nat) :=
  Nat.shiftRight (extend q.p (row q (Nat.mod x q.p)) q.levels) (shift q z)

theorem window_hit {R k w x z i v : Nat} {q : Tile}
    (ok : valid R k w q = true) (hi : i<w)
    (eq : (z+R*i)^4=x+k*v^4) (co : x.Coprime ((z+R*i)^4)) :
    (window q x z).testBit i = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨hp,inv⟩,level⟩,all⟩ := ok
  have hp0 : 0<q.p := by omega
  have hs : shift q z < q.p := Nat.mod_lt _ hp0
  have hr : R * shift q z ≡ z [MOD q.p] := by
    change R*((z*q.inv)%q.p)%q.p = z%q.p
    rw [Nat.mul_mod_mod,show R*(z*q.inv)=z*(R*q.inv) by ac_rfl,
      Nat.mul_mod,inv,mul_one,Nat.mod_mod]
  let j := (shift q z+i)%q.p
  have hj : j<q.p := Nat.mod_lt _ hp0
  have hc : R*j ≡ z+R*i [MOD q.p] := by
    change R*((shift q z+i)%q.p)%q.p = _
    rw [Nat.mul_mod_mod,Nat.mul_add]
    exact hr.add_right _
  have hc4 : (R*j)^4%q.p = (z+R*i)^4%q.p := hc.pow 4
  have he : (k*(v%q.p)^4)%q.p=(k*v^4)%q.p :=
    (Nat.ModEq.mul_left k (Nat.ModEq.pow 4 (show v%q.p ≡ v [MOD q.p] from Nat.mod_mod _ _)))
  have hx : ((z+R*i)^4%q.p+q.p-(k*v^4)%q.p)%q.p=x%q.p := by
    rw [eq,Nat.add_mod]
    have h1 := Nat.mod_lt x hp0
    have h2 := Nat.mod_lt (k*v^4) hp0
    by_cases lt : x%q.p+(k*v^4)%q.p < q.p
    · rw [Nat.mod_eq_of_lt lt,show x%q.p+(k*v^4)%q.p+q.p-(k*v^4)%q.p=x%q.p+q.p by omega,
          Nat.add_mod_right,Nat.mod_mod]
    · rw [Nat.mod_eq_sub_mod (by omega : q.p≤x%q.p+(k*v^4)%q.p),
          Nat.mod_eq_of_lt (by omega : x%q.p+(k*v^4)%q.p-q.p<q.p),
          show x%q.p+(k*v^4)%q.p-q.p+q.p-(k*v^4)%q.p=x%q.p by omega,Nat.mod_mod]
  have b := List.all_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr hj))
      (v%q.p) (List.mem_range.mpr (Nat.mod_lt _ hp0))
  simp only [permitted,hc4,he,hx,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at b
  have bit := b.resolve_left fun h => (show q.p≠1 by omega)
    (Nat.eq_one_of_dvd_coprimes co (Nat.dvd_of_mod_eq_zero h.2) (Nat.dvd_of_mod_eq_zero h.1))
  change (extend q.p (row q (x%q.p)) q.levels >>> shift q z).testBit i = true
  rw [Nat.testBit_shiftRight]
  exact extend_hit hp0 _ _ (by omega) bit
#print axioms window_hit
end Erdos939.Large1
