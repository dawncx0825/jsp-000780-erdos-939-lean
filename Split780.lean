import Generate780
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos939.Pure

/-- The odd part of m is fourth-full. -/
def Good (m : ℕ) := ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p^4 ∣ m

theorem good_left {m n : ℕ} (h : Good (m*n))
    (sep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p ∣ n → False) : Good m := by
  intro p hp h2 hm
  exact ((hp.coprime_iff_not_dvd.mpr (sep p hp h2 hm)).pow_left 4).dvd_of_dvd_mul_right
    (h p hp h2 (dvd_mul_of_dvd_left hm _))

theorem good_pair {m n : ℕ} (h : Good (m*n))
    (sep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p ∣ n → False) : Good m ∧ Good n :=
  ⟨good_left h sep,good_left (mul_comm m n ▸ h) (fun p hp h2 hn hm => sep p hp h2 hm hn)⟩

theorem good_full {m : ℕ} (h : Good m) (h2 : ¬ 2 ∣ m) : Nat.Full 4 m := by
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  exact h p (Nat.prime_of_mem_primeFactors hp) (by rintro rfl; contradiction) hd

theorem good_times16 {m : ℕ} (h : Good m) : Nat.Full 4 (16*m) := by
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  by_cases he : p = 2
  · subst p
    exact dvd_mul_right (2^4) _
  have hn : ¬ p ∣ 2 := fun h => he ((Nat.prime_two.dvd_iff_eq pp.ne_one).mp h).symm
  have h16 : ¬ p ∣ 16 := fun h => hn (pp.dvd_of_dvd_pow (show p ∣ 2^4 from h))
  have hm := (pp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left h16
  exact dvd_mul_of_dvd_right (h p pp he hm) _

theorem factors {x y a : ℕ} (hxy : y < x) (ha : 0 < a)
    (e : a + y^4 = x^4) (co : x.Coprime y) (hf : Nat.Full 4 a) :
    Good (x-y) ∧ Good (x+y) ∧ Good (x^2+y^2) := by
  have sub := Nat.sub_add_cancel hxy.le
  have eq : a = ((x-y)*(x+y))*(x^2+y^2) := by
    have hh : ((x-y)*(x+y))*(x^2+y^2)+y^4 = x^4 := by
      generalize x-y = u at *
      rw [← sub]
      ring
    omega
  have eq' : x^2+y^2 = (x-y)*(x+y) + 2*y^2 := by
    generalize x-y = u at *
    rw [← sub]
    ring
  have hga : Good a := fun p hp _ hd => hf p (Nat.mem_primeFactors.mpr ⟨hp,hd,ha.ne'⟩)
  rw [eq] at hga
  have hn (p : ℕ) (pp : p.Prime) (h2 : p ≠ 2) : ¬p ∣ 2 := fun h =>
    h2 ((Nat.prime_two.dvd_iff_eq pp.ne_one).mp h).symm
  obtain ⟨huv,hq⟩ := good_pair hga (by
    intro p hp h2 huv hq
    have hd := (Nat.dvd_add_iff_right huv).mpr (eq' ▸ hq)
    have hy' := (hp.dvd_mul.mp hd).resolve_left (hn p hp h2)
    have hx' := (Nat.dvd_add_iff_left hy').mpr hq
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes co
      (hp.dvd_of_dvd_pow hx') (hp.dvd_of_dvd_pow hy')))
  have hu := good_pair huv (by
    intro p hp h2 hu hv
    have hd : p ∣ 2*y := (Nat.dvd_add_iff_right hu).mpr (by rwa [show x-y+2*y=x+y by omega])
    have hy' := (hp.dvd_mul.mp hd).resolve_left (hn p hp h2)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes co ((Nat.dvd_add_iff_left hy').mpr hv) hy'))
  exact ⟨hu.1,hu.2,hq⟩

theorem q_odd {x y : ℕ} (co : x.Coprime y) : ¬4 ∣ x^2+y^2 := by
  intro h
  have sq (z : ℕ) : (2 ∣ z ∧ 4 ∣ z^2) ∨ z^2 % 4 = 1 := by
    have h0 : z^2 % 4 = ((z%4)*(z%4))%4 := by rw [pow_two,← Nat.mul_mod]
    have hz : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
    rcases hz with hz|hz|hz|hz <;> rw [hz] at h0 <;> omega
  have h1 := sq x
  have h2 := sq y
  exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes co (by omega) (by omega))

def oddQ (q : ℕ) := if 2 ∣ q then q/2 else q

theorem full_oddQ {q : ℕ} (hg : Good q) (h : ¬4 ∣ q) : Nat.Full 4 (oddQ q) := by
  unfold oddQ
  split
  · rename_i h2
    have e : q/2*2=q := Nat.div_mul_cancel h2
    have h' : Good (q/2*2) := by rwa [e]
    exact good_full (good_left h' (fun p hp hp' _ hd =>
      hp' ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)) (by omega)
  · exact good_full hg (by assumption)

end Erdos939.Pure
