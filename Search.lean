import Tile
import ab.FastCheck780
import Mathlib.Tactic.Ring

namespace Erdos939.Large1

set_option maxHeartbeats 1200000

def collect (x z : Nat) : List Tile → Nat → Nat
  | [], a => a
  | q::qs, a =>
    if Nat.beq a 0 then 0 else collect x z qs (Nat.land a (window q x z))

theorem collect_hit {R k w x z i v : Nat} {qs : List Tile} {a : Nat}
    (ok : qs.all (valid R k w) = true) (hi : i<w)
    (eq : (z+R*i)^4=x+k*v^4) (co : x.Coprime ((z+R*i)^4))
    (ha : a.testBit i = true) : (collect x z qs a).testBit i = true := by
  induction qs generalizing a with
  | nil => exact ha
  | cons q qs ih =>
    obtain ⟨qok,rem⟩ := (Bool.and_eq_true ..).mp ok
    rw [collect]
    split
    · rename_i e
      simp [Nat.beq_eq.mp e] at ha
    · apply ih rem
      change (a &&& window q x z).testBit i = true
      simp [ha,window_hit qok hi eq co]

def reject (k x t : Nat) : Bool :=
  let y := t^4
  let d := Nat.sub y x
  !(Nat.blt x d && Nat.blt y (2^74) && Nat.beq (Nat.gcd x y) 1 &&
       Nat.beq (Nat.mod d k) 0 && Strip.hit4 (Nat.div d k))

theorem reject_eq {k x t v : Nat} (hk : 0<k)
    (eq : t^4=x+k*v^4) (co : x.Coprime (t^4)) (ord : x<k*v^4)
    (b : t^4<2^74) : reject k x t = false := by
  have limit : v^4<2^74 := (Nat.le_mul_of_pos_left _ hk).trans_lt (by omega)
  have sub : Nat.sub (t^4) x=k*v^4 :=
    (show t^4-x=k*v^4 by omega)
  have dz : Nat.mod (k*v^4) k = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have dv : Nat.div (k*v^4) k = v^4 := Nat.mul_div_cancel_left _ hk
  simp only [reject]
  rw [sub,Nat.blt_eq.mpr ord,Nat.blt_eq.mpr b,Nat.beq_eq.mpr co.gcd_eq_one,
    dz,Nat.beq_eq.mpr rfl,dv,Strip.hit4_ok limit]
  rfl

def raw (R k w x z : Nat) := (List.range w).all fun i => reject k x (z+R*i)

def sweep (R k w x z : Nat) (qs : List Tile) : Bool :=
  let live := collect x z qs ((1 <<< w)-1)
  Nat.beq live 0 || (List.range w).all fun i =>
    !(live.testBit i) || reject k x (z+R*i)

theorem sweep_false {R k w x z i v : Nat} {qs : List Tile}
    (ok : qs.all (valid R k w) = true) (hi : i<w) (hk : 0<k)
    (eq : (z+R*i)^4=x+k*v^4) (co : x.Coprime ((z+R*i)^4))
    (ord : x<k*v^4) (b : (z+R*i)^4<2^74) :
    sweep R k w x z qs = false := by
  have ha : ((1 <<< w)-1 : Nat).testBit i = true := by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]
  have hl := collect_hit ok hi eq co ha
  by_contra bad
  have yes : sweep R k w x z qs = true := by simpa using bad
  rcases (Bool.or_eq_true ..).mp yes with e|l
  · simp [Nat.beq_eq.mp e] at hl
  · have hu := List.all_eq_true.mp l _ (List.mem_range.mpr hi)
    simp [hl,reject_eq hk eq co ord b] at hu

def offsets (k r : Nat) : List Nat :=
  (List.range (64*k)).filter fun z =>
    let a := z^4%(256*k)
    a == r || a == (r+16*k)%(256*k)

private theorem fourth_period (k t : Nat) :
    (t%(64*k))^4 % (256*k) = t^4%(256*k) := by
  let a := t%(64*k)
  let b := t/(64*k)
  have e : t=a+64*k*b := (Nat.mod_add_div _ _).symm
  have eq : t^4 = a^4 + 256*k*(a^3*b+96*a^2*k*b^2+4096*a*k^2*b^3+65536*k^3*b^4) := by
    calc
      _ = (a+64*k*b)^4 := congrArg (·^4) e
      _ = _ := by ring
  rw [eq, Nat.add_mul_mod_self_left]

theorem offset_hit {x t k v : Nat} (hk : 0<k) (lt : k<16)
    (eq : t^4=x+k*v^4) (ev : 16 ∣ k*v^4) :
    t%(64*k) ∈ offsets k (x%(256*k)) := by
  have pow16 (u : Nat) : u^4%16 = 0 ∨ u^4%16 = 1 := by
    have f : ∀ n : Fin 16, n.val^4%16=0 ∨ n.val^4%16=1 := by decide
    rw [Nat.pow_mod]
    exact f ⟨u%16,Nat.mod_lt _ (by decide)⟩
  have he : v%2=0 := by
    have a := Nat.mod_eq_zero_of_dvd ev
    rw [Nat.mul_mod,Nat.mod_eq_of_lt lt] at a
    rcases pow16 v with e|e
    · by_contra h
      have h2 : v^4%2=1 := by rw [Nat.pow_mod,show v%2=1 by omega]
      omega
    · rw [e,mul_one,Nat.mod_eq_of_lt lt] at a
      omega
  obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero he
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  simp only [fourth_period, Bool.or_eq_true, beq_iff_eq,eq]
  rcases pow16 u with h|h
  · obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero h
    left
    rw [mul_pow,ha,show k*(2^4*(16*a))=256*k*a by ring,Nat.add_mul_mod_self_left]
  · have e : u^4=1+16*(u^4/16) := by omega
    right
    rw [mul_pow,e,show x+k*(2^4*(1+16*(u^4/16)))=
      (x+16*k)+256*k*(u^4/16) by ring,Nat.add_mul_mod_self_left,Nat.mod_add_mod]

def test (k w : Nat) (qs : List Tile) (x : Nat) : Bool :=
  (offsets k (x%(256*k))).all fun z => sweep (64*k) k w x z qs

theorem test_sound {k w x t v : Nat} {qs : List Tile} (hk : 0<k) (lt : k<16)
    (ok : qs.all (valid (64*k) k w) = true) (covered : t<64*k*w)
    (checked : test k w qs x = true)
    (eq : t^4=x+k*v^4) (ev : 16 ∣ k*v^4) (co : x.Coprime (t^4))
    (ord : x<k*v^4) (b : t^4<2^74) : False := by
  have h := List.all_eq_true.mp checked _ (offset_hit hk lt eq ev)
  have hi : t/(64*k)<w := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm w])
  have e : (t%(64*k)+64*k*(t/(64*k)))^4=t^4 := by rw [Nat.mod_add_div]
  rw [sweep_false ok hi hk (e.trans eq) (by rwa [e]) ord (by rwa [e])] at h
  contradiction

#print axioms test_sound
end Erdos939.Large1
