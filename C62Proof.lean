import C62Boost
import Mathlib.Data.Nat.GCD.Basic

namespace Erdos939.C62
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 70000

theorem fold_bit {i j k z v : Nat} (lt : z < 2^k)
    (h : v.testBit (i+z*j) = true) : (fold j k v).testBit i = true := by
  induction k generalizing i z with
  | zero =>
    have : z=0 := by simpa using lt
    simpa [fold,this] using h
  | succ k ih =>
    change ((fold j k v) ||| ((fold j k v) >>> (2^k*j))).testBit i = true
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight]
    by_cases h' : z < 2^k
    · exact .inl (ih h' h)
    · rw [Nat.pow_succ] at lt
      right
      apply ih (z:=z-2^k) (by omega)
      rw [Nat.sub_mul]
      have hle := Nat.mul_le_mul_right j (show 2^k ≤ z by omega)
      rwa [show 2^k*j+i+(z*j-2^k*j)=i+z*j by omega]

theorem project_bit {k m x y odd even : Nat}
    (hm : 0 < m) (hd : 65521 ∣ m) (hk : m ≤ 2^k*65521)
    (e : (x+y)/16 = (x/16+1)+y/16)
    (yo : odd.testBit ((y/16)%m) = true)
    (ec : even.testBit (((x+y)/16)%m) = true) :
    (project k m x odd even).testBit ((y/16)%65521) = true := by
  let s := (x/16+1)%m
  have hs : s < m := Nat.mod_lt _ hm
  have hy := Nat.mod_lt (y/16) hm
  have hz : ((y/16)%m)/65521 < 2^k :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 65521)).mpr (Nat.lt_of_lt_of_le hy hk)
  change (fold 65521 k (odd &&& ((even ||| (even <<< m)) >>> s))).testBit _ = true
  apply fold_bit hz
  rw [← Nat.mod_mod_of_dvd (y/16) hd, Nat.mul_comm (((y/16)%m)/65521), Nat.mod_add_div,
      Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true]
  refine ⟨yo, ?_⟩
  have de : (x+y)/16%m=(s+y/16%m)%m := by rw [e,Nat.add_mod]
  rw [de] at ec
  by_cases hp : s+y/16%m < m
  · exact Or.inl (by rwa [Nat.mod_eq_of_lt hp] at ec)
  · have he : m ≤ s+y/16%m := by omega
    rw [Nat.mod_eq_sub_mod he, Nat.mod_eq_of_lt (show s+y/16%m-m < m by omega)] at ec
    exact Or.inr (by simp [Nat.testBit_shiftLeft,he,ec])

theorem check_final {x y : Nat} {ys : List Nat}
    (h : finalCheck x ys = true) (hy : y ∈ ys)
    (he : hit (x+y)=true) (hc : Nat.Coprime x y) : False := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    rw [finalCheck,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with h1|h1
    · subst z
      have hb : Nat.beq (x.gcd y) 1 = true := Nat.beq_eq.mpr hc.gcd_eq_one
      have fail := h.1
      simp [he,hb] at fail
    · exact ih h.2 h1

theorem check_probe {x y i v : Nat} {t : Tree}
    (h : probe x t v = true) (place : locate y t i = true) (live : v.testBit i = true)
    (he : hit (x+y)=true) (hc : Nat.Coprime x y) : False := by
  induction t generalizing i v with
  | leaf ys =>
    rw [probe,Bool.or_eq_true] at h
    rcases h with hz | ok
    · rw [Nat.beq_eq] at hz
      simp [hz] at live
    · rw [locate] at place
      exact check_final ok (List.contains_iff_mem.mp place) he hc
  | branch k a b ia ib =>
    rw [probe,Bool.or_eq_true] at h
    rcases h with hz | ok
    · rw [Nat.beq_eq] at hz
      simp [hz] at live
    rw [Bool.and_eq_true] at ok
    rw [locate] at place
    split at place
    · rename_i big
      rw [Nat.ble_eq] at big
      apply ib ok.2 place
      change (v >>> k).testBit (i-k) = true
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le big]
      exact live
    · rename_i big
      rw [Nat.ble_eq] at big
      have small : i < k := by omega
      apply ia ok.1 place
      change (v % (1 <<< k)).testBit i = true
      simp [Nat.shiftLeft_eq, Nat.testBit_mod_two_pow,small,live]

theorem sig_live {a : Boost} {x y : Nat}
    (e : (x+y)/16 = (x/16+1)+y/16)
    (yo : validZ a y = true)
    (ec : validC (x+y) = true ∧ extraC (x+y) = true) :
    (sig2 a x).testBit (y/16%65521) = true := by
  simp only [validZ,validY,validC,validFold,extraC,Bool.and_eq_true] at yo ec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,a3⟩,a5⟩,a7⟩,a11⟩,a13⟩,_⟩,a17⟩,a19⟩,a23⟩,a29⟩ := yo
  obtain ⟨⟨⟨⟨⟨⟨⟨e2,e3⟩,e5⟩,e7⟩,e11⟩,e13⟩,_⟩,⟨⟨⟨e17,e19⟩,e23⟩,e29⟩⟩ := ec
  simp only [sig2,sig,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact project_bit (by decide) (by decide) (by decide) e a2 e2
  · exact project_bit (by decide) (by decide) (by decide) e a3 e3
  · exact project_bit (by decide) (by decide) (by decide) e a5 e5
  · exact project_bit (by decide) (by decide) (by decide) e a7 e7
  · exact project_bit (by decide) (by decide) (by decide) e a11 e11
  · exact project_bit (by decide) (by decide) (by decide) e a13 e13
  · exact project_bit (by decide) (by decide) (by decide) e a17 e17
  · exact project_bit (by decide) (by decide) (by decide) e a19 e19
  · exact project_bit (by decide) (by decide) (by decide) e a23 e23
  · exact project_bit (by decide) (by decide) (by decide) e a29 e29

theorem apply_pair {x y : Nat} {a : Boost} {xs ys : List Nat}
    (ok : run a xs = true) (support : ys.all (validZ a) = true)
    (hx : x ∈ xs) (hy : y ∈ ys) (odd : x%2=1)
    (cop : Nat.Coprime x y) (div : 16 ∣ x+y)
    (hc : validC (x+y)=true ∧ extraC (x+y)=true) : False := by
  have pick : probe x a.base.t (Nat.mod (sig2 a x) (Nat.shiftLeft 1 65521)) = true := by
    induction xs with
    | nil => simp at hx
    | cons z zs ih =>
      rw [run,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hx with h|h
      · subst z; exact ok.1
      · exact ih ok.2 h
  have ht := List.all_eq_true.mp support _ hy
  have he : (x+y)/16 = (x/16+1)+y/16 := by omega
  have hs := sig_live he ht hc
  simp only [validZ,validY,Bool.and_eq_true] at ht
  apply check_probe pick ht.1.1.1.1.2 _ ((Bool.and_eq_true ..).mp hc.1).2 cop
  change (sig2 a x % (1 <<< 65521)).testBit _ = true
  have hl := Nat.mod_lt (y/16) (by decide : 0 < 65521)
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow]
  simp only [hl, decide_true, hs, Bool.and_self]

#print axioms apply_pair
end Erdos939.C62
