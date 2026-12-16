import Generate780
import Mathlib.Data.Nat.Factorization.Basic

/-! Small-prime removal.  For n < 2^74, removing all powers of all primes
≤ 300 from a fourth-full n leaves a single jth power, j ∈ {4,5,6,7}. -/
namespace Erdos939.Strip

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

def P : Nat := 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210

private def ps := (Finset.range 301).filter Nat.Prime

private theorem pe : P = ∏ p ∈ ps, p := by decide +kernel

private theorem psq : Squarefree P := by
  rw [pe]
  have hp {p : Nat} (h : p ∈ ps) : Nat.Prime p := (Finset.mem_filter.mp h).2
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb h => ?_)
    fun p h => (hp h).squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp ha) (hp hb)).mpr h)

private theorem divides {p : Nat} (hp : p.Prime) (h : p < 301) : p ∣ P := by
  rw [pe]
  exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hp⟩)

theorem small {n : Nat} (hn : 0<n) (hf : Nat.Full 4 n) : n.gcd P ^ 4 ∣ n := by
  have hg := Nat.gcd_pos_of_pos_left P hn
  have sf := psq.squarefree_of_dvd (Nat.gcd_dvd_right n P)
  apply (Nat.factorization_le_iff_dvd (by positivity) hn.ne').mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n.gcd P
    · have h := (hp.pow_dvd_iff_le_factorization hn.ne').mp
        (hf p (Nat.mem_primeFactors.mpr ⟨hp, hd.trans (Nat.gcd_dvd_left n P),hn.ne'⟩))
      have := sf.natFactorization_le_one p
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

def rest (n : Nat) := n / n.gcd ((n.gcd P)^74)

private theorem rest_full {n : Nat} (hn : 0<n) (h : n < 2^74) (hf : Nat.Full 4 n) :
    0 < rest n ∧ rest n < 2^74 ∧ Nat.Full 4 (rest n) ∧
      (∀ p : Nat, p.Prime → p ∣ rest n → 301 ≤ p) := by
  have hg := Nat.gcd_pos_of_pos_left P hn
  have hr : 0 < rest n := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hn)
  have hp {p : Nat} (pr : Nat.Prime p) (hd : p ∣ rest n) :
      301 ≤ p ∧ 4 ≤ (rest n).factorization p := by
    have hm := pr.factorization_pos_of_dvd hr.ne' hd
    have hd' := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _) : rest n ∣ n)
    have hf' := (pr.pow_dvd_iff_le_factorization hn.ne').mp
      (hf p (Nat.mem_primeFactors.mpr ⟨pr, hd', hn.ne'⟩))
    have bound : n.factorization p < 74 := by
      by_contra! bad
      have hle := Nat.le_of_dvd hn ((pr.pow_dvd_iff_le_factorization hn.ne').mpr bad)
      exact Nat.not_le_of_lt h ((Nat.pow_le_pow_left pr.two_le 74).trans hle)
    have e : (rest n).factorization p = n.factorization p -
        min (n.factorization p) (74 * (n.gcd P).factorization p) := by
      rw [rest,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
        Nat.factorization_gcd hn.ne' (by positivity), Finsupp.inf_apply,
        Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have hnle : 301 ≤ p := by
      by_contra! hlt
      have := pr.factorization_pos_of_dvd hg.ne' (Nat.dvd_gcd hd' (divides pr hlt))
      omega
    exact ⟨hnle,by omega⟩
  refine ⟨hr, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h, ?_, fun p pr hd => (hp pr hd).1⟩
  intro p hmem
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  exact (pr.pow_dvd_iff_le_factorization hr.ne').mpr (hp pr hd).2

private theorem power {n : Nat} (hn : 0<n) (h : n < 2^74) (hf : Nat.Full 4 n)
    (large : ∀ p : Nat, p.Prime → p ∣ n → 301 ≤ p) :
    ∃ x : Nat, n=x^4 ∨ n=x^5 ∨ n=x^6 ∨ n=x^7 := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,_,eq⟩ := full4_decompose hn hf
  have lower {t : Nat} (ht : 0<t) (hd : t ∣ n) : t=1 ∨ 301 ≤ t := by
    by_cases e : t=1
    · exact .inl e
    exact .inr ((large t.minFac (Nat.minFac_prime e) (Nat.minFac_dvd t |>.trans hd)).trans
      (Nat.le_of_dvd ht (Nat.minFac_dvd t)))
  have ax := lower hx (show x ∣ n by rw [eq];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  have ay := lower hy (show y ∣ n by rw [eq];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) _)
  have az := lower hz (show z ∣ n by rw [eq];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) _) _)
  have aw := lower hw (show w ∣ n by rw [eq];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) _)
  have heavy {a b c d : Nat} (xa : a ≤ x) (yb : b ≤ y) (zc : c ≤ z) (wd : d ≤ w)
      (hh : 2^74 ≤ a^4 * (b^5 * (c^6 * d^7))) : False := by
    rw [eq] at h
    exact Nat.not_le_of_lt h (hh.trans (Nat.mul_le_mul (Nat.pow_le_pow_left xa _)
      (Nat.mul_le_mul (Nat.pow_le_pow_left yb _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left zc _) (Nat.pow_le_pow_left wd _)))))
  rcases ax with ax|ax
  · rcases ay with ay|ay
    · rcases az with az|az
      · exact ⟨w,.inr (.inr (.inr (by simp [eq,ax,ay,az])))⟩
      · rcases aw with aw|aw
        · exact ⟨z,.inr (.inr (.inl (by simp [eq,ax,ay,aw])))⟩
        · exact (heavy hx hy az aw (by decide)).elim
    · rcases az with az|az
      · rcases aw with aw|aw
        · exact ⟨y,.inr (.inl (by simp [eq,ax,az,aw]))⟩
        · exact (heavy hx ay hz aw (by decide)).elim
      · exact (heavy hx ay az hw (by decide)).elim
  · rcases ay with ay|ay
    · rcases az with az|az
      · rcases aw with aw|aw
        · exact ⟨x,.inl (by simp [eq,ay,az,aw])⟩
        · exact (heavy ax hy hz aw (by decide)).elim
      · exact (heavy ax hy az hw (by decide)).elim
    · exact (heavy ax ay hz hw (by decide)).elim

theorem rest_power {n : Nat} (hn : 0<n) (h : n < 2^74) (hf : Nat.Full 4 n) :
    ∃ x : Nat, rest n=x^4 ∨ rest n=x^5 ∨ rest n=x^6 ∨ rest n=x^7 := by
  obtain ⟨hr,ht,f,l⟩ := rest_full hn h hf
  exact power hr ht f l

#print axioms rest_power
#print axioms small
end Erdos939.Strip
