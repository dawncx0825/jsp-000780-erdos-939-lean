import SqPrimeBools
import Generate780

namespace SqLite
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private lemma test_safe {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1,?_⟩
  intro m lo hi d
  have hm : p.sqrt < 32 := Nat.sqrt_lt.mpr h.1.2
  have z := List.all_eq_true.mp h.2 (m-2) (List.mem_range.mpr (by omega))
  have hlt : m < p := hi.trans_lt (Nat.sqrt_lt_self h.1.1)
  simp [hlt.ne,Nat.sub_add_cancel lo,Nat.mod_eq_zero_of_dvd d] at z

private lemma pack_safe {l : List ℕ} {n : ℕ} (h : pack l n = true) : Squarefree n := by
  induction l generalizing n with
  | nil =>
    simp only [pack,beq_iff_eq] at h
    simp [h]
  | cons p ps ih =>
    simp only [pack,Bool.and_eq_true,beq_iff_eq] at h
    have d : p ∣ n := Nat.dvd_of_mod_eq_zero h.1.1.2
    have z : Squarefree (p*(n/p)) := Nat.squarefree_mul_iff.mpr
      ⟨h.1.2,(test_safe h.1.1.1).squarefree,ih h.2⟩
    rwa [Nat.mul_div_cancel' d] at z

theorem squarefree_P : Squarefree P := pack_safe checked_pack

theorem prod_square {x y : ℕ} (xp : 0 < x) (yp : 0 < y)
    (fx : Nat.Full 2 x) (fy : Nat.Full 2 y) :
    ((x*y).gcd P)^2 ∣ x*y := by
  have pos : 0 < x*y := Nat.mul_pos xp yp
  have gd := Nat.gcd_dvd_left (x*y) P
  have gp : 0 < (x*y).gcd P := Nat.gcd_pos_of_pos_left P pos
  have sf := squarefree_P.squarefree_of_dvd (Nat.gcd_dvd_right (x*y) P)
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 gp.ne') pos.ne', Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  have small := sf.natFactorization_le_one p
  by_cases hp : p.Prime
  · by_cases d : p ∣ x*y
    · have pd : p^2 ∣ x*y := by
        rcases hp.dvd_mul.mp d with d|d
        · exact dvd_mul_of_dvd_left (fx p (Nat.mem_primeFactors.mpr ⟨hp,d,xp.ne'⟩)) _
        · exact dvd_mul_of_dvd_right (fy p (Nat.mem_primeFactors.mpr ⟨hp,d,yp.ne'⟩)) _
      have := (hp.pow_dvd_iff_le_factorization pos.ne').mp pd
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ (x*y).gcd P from fun e => d (e.trans gd))]
      simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]


#print axioms prod_square
end SqLite
