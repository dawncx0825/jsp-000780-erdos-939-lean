import Shape62
import Delta780
namespace Erdos939.Cover
open Erdos939.C62

-- Product of odd primes through 173. Only positivity is needed for soundness.
def P : Nat := 83294951893662609690425847675448128125490254797437431023480841994855
def keep (u : Nat) := Nat.beq (Nat.gcd (u / Nat.gcd u P) P) 1

theorem keep_ok {u : Nat} (hu : Squarefree u) : keep u = true :=
  Nat.beq_eq.mpr (Nat.coprime_div_gcd_of_squarefree hu (by decide : P ≠ 0)).gcd_eq_one

def height (s : Nat) := if s = 0 then 2^73-1 else 2^74-1
def weight (s : Nat) := if s = 0 then 2^222-1 else if s = 1 then 2^91-1 else 2^74-1

def tagOf (y z w : Nat) :=
  if y == 1 && w == 1 then (if z == 1 then 0 else 1) else 2

def factors : List (Nat × Nat × Nat) :=
  let m := 2^74-1
  (roots 7 m).flatMap fun w =>
  (roots 6 (m/w^7)).flatMap fun z =>
  ((roots 5 (m/(z^6*w^7))).filter fun y => keep (y*z*w)).map fun y =>
    (y^5*(z^6*w^7),y*z^2*w^3,tagOf y z w)

def window (s c d : Nat) := min (height s / c) (weight s / (c*d^2))

def subset (s r tag : Nat) :=
  (factors.filter fun p => Nat.beq p.2.2 tag && Nat.beq (Nat.mod p.1 16) r &&
     Nat.ble 1 (window s p.1 p.2.1)).map fun p => (p.1,window s p.1 p.2.1)

def expandRow (p : Nat × Nat) := (roots 4 p.2).map fun x => x^4*p.1

def rows (s r tag : Nat) := (subset s r tag).flatMap expandRow

private theorem factors_ok {y z w : Nat} (oy : y%2=1) (oz : z%2=1) (ow : w%2=1)
    (hs : Squarefree (y*z*w)) (hc : y^5*(z^6*w^7) ≤ 2^74-1) :
    (y^5*(z^6*w^7),y*z^2*w^3,tagOf y z w) ∈ factors := by
  have hy : 0<y := by omega
  have hz : 0<z := by omega
  have hw : 0<w := by omega
  have h2 := (Nat.le_mul_of_pos_left _ (by positivity : 0<y^5)).trans hc
  have h3 := (Nat.le_mul_of_pos_left _ (by positivity : 0<z^6)).trans h2
  exact List.mem_flatMap.mpr ⟨w,mem_roots (by decide) ow h3,List.mem_flatMap.mpr
    ⟨z,mem_roots (by decide) oz ((Nat.le_div_iff_mul_le (by positivity)).mpr h2),
     List.mem_map.mpr ⟨y,List.mem_filter.mpr
       ⟨mem_roots (by decide) oy ((Nat.le_div_iff_mul_le (by positivity)).mpr hc),
        keep_ok hs⟩,rfl⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem cover {n s : Nat} (o : n%2=1) (f : Nat.Full 4 n)
    (h : n ≤ height s) (hwgt : n*delta780 n^2 ≤ weight s) :
    ∃ t : Nat, t ≤ 2 ∧ n ∈ rows s (n%16) t ∧
      (t ≠ 2 → ∃ u : Nat, u^2 = n) ∧ (t = 0 → delta780 n = 1) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,he,hd⟩ := full4_decompose_delta (by omega : 0<n) f
  have all : x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ w%2=1 := by
    rw [he] at o
    have hm {u v : Nat} (h : (u*v)%2=1) : u%2=1 ∧ v%2=1 := by
      rw [Nat.mul_mod] at h
      have a : u%2=0 ∨ u%2=1 := by omega
      have b : v%2=0 ∨ v%2=1 := by omega
      rcases a with a|a <;> rcases b with b|b <;> first | exact ⟨a,b⟩ | simp [a,b] at h
    have po {u k : Nat} (k0 : k ≠ 0) (h : u^k%2=1) : u%2=1 := by
      rw [Nat.pow_mod] at h
      by_contra hh
      rw [show u%2=0 by omega, zero_pow k0] at h
      contradiction
    obtain ⟨u,v⟩ := hm o
    obtain ⟨a,b⟩ := hm v
    exact ⟨po (by decide) u,po (by decide) a,po (by decide) (hm b).1,po (by decide) (hm b).2⟩
  obtain ⟨ox,oy,oz,ow⟩ := all
  have hr : (y^5 * (z^6*w^7))%16 = n%16 := by
    rw [he,Nat.mul_mod (x^4),fourth_one ox,one_mul,Nat.mod_mod]
  rw [he] at h
  rw [hd,he,mul_assoc] at hwgt
  have lim : height s ≤ 2^74-1 := by unfold height; split <;> decide
  have hc := (Nat.le_mul_of_pos_left _ (by positivity : 0<x^4)).trans (h.trans lim)
  have hlim : x^4 ≤ window s (y^5*(z^6*w^7)) (y*z^2*w^3) :=
    le_min ((Nat.le_div_iff_mul_le (by positivity)).mpr h)
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hwgt)
  refine ⟨tagOf y z w,?_,?_,?_,?_⟩
  · unfold tagOf; split_ifs <;> decide
  · exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨factors_ok oy oz ow hs hc, (Bool.and_eq_true ..).mpr
         ⟨(Bool.and_eq_true ..).mpr ⟨Nat.beq_eq.mpr rfl,Nat.beq_eq.mpr hr⟩,
          Nat.ble_eq.mpr (Nat.lt_of_lt_of_le (by positivity : 0 < x^4) hlim)⟩⟩,rfl⟩,
      List.mem_map.mpr ⟨x,mem_roots (by decide) ox hlim,he.symm⟩⟩
  · intro ht
    have e : y=1 ∧ w=1 := by
      by_contra hne
      simp [tagOf, hne] at ht
    rw [e.1,e.2] at he
    exact ⟨x^2*z^3,by rw [he]; ring⟩
  · intro ht
    have e : y=1 ∧ w=1 := by
      by_contra hne
      simp [tagOf, hne] at ht
    have ez : z=1 := by simpa [tagOf,e.1,e.2] using ht
    simp [hd,e.1,e.2,ez]

def chunks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | j+1, xs => if xs.isEmpty then [] else xs.take 1024 :: chunks j (xs.drop 1024)

theorem flatten_chunks {j : Nat} {xs : List Nat} (h : xs.length ≤ j) :
    (chunks j xs).flatten = xs := by
  induction j generalizing xs with
  | zero => have ez : xs = [] := List.length_eq_zero_iff.mp (by omega)
            simp [chunks,ez]
  | succ j ih =>
    rw [chunks]
    split
    · rename_i e
      simp [List.isEmpty_iff.mp e]
    · rw [List.flatten_cons,ih (by rw [List.length_drop];omega),List.take_append_drop]

def valuesParts (s r t : Nat) :=
  let l := rows s r t
  chunks l.length l
def values (s r t : Nat) := (valuesParts s r t).flatten

theorem values_eq (s r t : Nat) : values s r t = rows s r t :=
  flatten_chunks le_rfl

#print axioms cover
#print axioms values_eq
end Erdos939.Cover
