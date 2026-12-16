import Mathlib.Data.Nat.GCD.Basic

/-! Product-modulus cover of fourth powers. No condition that the factors
are coprime is necessary, since extra residues are safe here. -/
namespace Erdos939.Diff

def support (m : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< ((x^4)%m)) ||| support m xs

theorem support_hit {m x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    (support m xs).testBit ((x^4)%m) = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst x
      simp [support,Nat.testBit_shiftLeft]
    · simp [support,ih h]

def lift (m q : Nat) (rs : List Nat) : List Nat :=
  let mask := support q (List.range q)
  rs.flatMap fun r =>
    (List.range q).filterMap fun z =>
      let t := r+m*z
      if mask.testBit (t%q) then some t else none

def Complete (m : Nat) (rs : List Nat) : Prop := ∀ x : Nat, x^4%m ∈ rs

theorem lift_complete {m q : Nat} {rs : List Nat}
    (hm : 0 < m) (hq : 0 < q) (hc : Complete m rs) : Complete (m*q) (lift m q rs) := by
  intro x
  let t := x^4 % (m*q)
  have low : t % m = x^4%m := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have high : t % q = x^4%q := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have hz : t / m < q := (Nat.div_lt_iff_lt_mul hm).mpr
    (by rw [Nat.mul_comm q m]; exact Nat.mod_lt _ (Nat.mul_pos hm hq))
  refine List.mem_flatMap.mpr ⟨t%m,low.symm ▸ hc x, List.mem_filterMap.mpr
    ⟨t/m,List.mem_range.mpr hz,?_⟩⟩
  have bit : (support q (List.range q)).testBit (t%q) = true := by
    rw [high,Nat.pow_mod]
    exact support_hit (List.mem_range.mpr (Nat.mod_lt _ hq))
  change (if (support q (List.range q)).testBit ((t%m+m*(t/m))%q) then
    some (t%m+m*(t/m)) else none) = some t
  rw [Nat.mod_add_div,ite_eq_left bit]

def roots : List Nat → List Nat
  | [] => [0]
  | q::qs => lift qs.prod q (roots qs)

theorem complete {qs : List Nat} (h : 0 < qs.prod) : Complete qs.prod (roots qs) := by
  induction qs with
  | nil => intro x; simp [roots,Nat.mod_one]
  | cons q qs ih =>
    rw [List.prod_cons] at h
    have hm := Nat.pos_of_mul_pos_left h
    have hq := Nat.pos_of_mul_pos_right h
    rw [List.prod_cons,Nat.mul_comm,roots]
    exact lift_complete hm hq (ih hm)

def shortTest (m mask k cap : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, x =>
    if x^4 ≤ cap then mask.testBit (k*x^4%m) && shortTest m mask k cap fuel (x+1)
    else true

theorem short_mem {m mask k cap x : Nat} (hb : x^4 ≤ cap)
    (fuel z : Nat) (hz : z ≤ x) (hf : x < z + fuel)
    (ok : shortTest m mask k cap fuel z = true) :
    mask.testBit (k*x^4%m) = true := by
  induction fuel generalizing z with
  | zero => omega
  | succ f ih =>
    have h := Nat.le_trans (Nat.pow_le_pow_left hz 4) hb
    rw [shortTest,ite_eq_left h,Bool.and_eq_true] at ok
    by_cases eq : z=x
    · exact eq ▸ ok.1
    · exact ih (z+1) (by omega) (by omega) ok.2

def family (m mask cutoff : Nat) (rs : List Nat) (p : Nat × Nat) : Bool :=
  if p.2 < (cutoff+1)^4 then shortTest m mask p.1 p.2 cutoff 1
  else rs.all fun t => mask.testBit (p.1*t%m)

theorem family_mem {m mask cutoff k cap x : Nat} {rs : List Nat}
    (hc : Complete m rs) (hx : 0 < x) (hb : x^4 ≤ cap)
    (ok : family m mask cutoff rs (k,cap) = true) :
    mask.testBit (k*x^4%m) = true := by
  unfold family at ok
  split at ok
  · rename_i h
    have hl : x < cutoff+1 :=
      (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (Nat.lt_of_le_of_lt hb h)
    exact short_mem hb cutoff 1 hx (by omega) ok
  · have hm : mask.testBit (k*(x^4%m)%m) = true :=
      List.all_eq_true.mp ok _ (hc x)
    rwa [Nat.mul_mod_mod] at hm

theorem family_cover {qs : List Nat} {mask cutoff n : Nat} {fs : List (Nat × Nat)}
    (pos : 0 < qs.prod)
    (ok : fs.all (family qs.prod mask cutoff (roots qs)) = true)
    (hn : ∃ p ∈ fs, ∃ x : Nat, 0 < x ∧ x^4 ≤ p.2 ∧ n = p.1*x^4) :
    mask.testBit (n%qs.prod) = true := by
  obtain ⟨⟨k,cap⟩,hp,x,hx,hb,rfl⟩ := hn
  exact family_mem (complete pos) hx hb (List.all_eq_true.mp ok _ hp)

#print axioms family_cover
end Erdos939.Diff
