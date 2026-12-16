import DeltaSquare780
import PureCheck780

namespace Erdos939.SquarePair
open Erdos939.Pure

theorem root_full {u : ℕ} (fu : Nat.Full 4 (u^2)) : Nat.Full 2 u := by
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hne := (Nat.mem_primeFactors.mp hp).2.2
  apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  rw [←pow_mul]
  exact fu p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    hd.trans (dvd_pow_self _ (by decide)),pow_ne_zero _ hne⟩)

theorem root_shape {u : ℕ} (hu : 0 < u) (fu : Nat.Full 4 (u^2))
    (weight : u^2 * delta780 (u^2)^2 < 2^74) :
    ∃ d x : ℕ, 0 < d ∧ 0 < x ∧ u = d^3*x^2 ∧ u*d^2 < 2^37 := by
  obtain ⟨d,t,hd,ht,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hu
  have hdelta : delta780 (u^2) = d^2 := by
    apply delta780_unique (t:=t) (by positivity)
    · rw [←he]; ring
    · intro p _
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      have := hs.natFactorization_le_one p
      omega
  have hdvd : d ∣ t := by
    apply (Nat.factorization_le_iff_dvd hd.ne' ht.ne').mp
    intro p
    by_cases hp : p.Prime
    · by_cases hdp : p ∣ d
      · have hpu : p ∣ u := by rw [←he]; exact dvd_mul_of_dvd_right hdp _
        have h2 := root_full fu p (Nat.mem_primeFactors.mpr ⟨hp,hpu,hu.ne'⟩)
        have h2' := (hp.pow_dvd_iff_le_factorization hu.ne').mp h2
        rw [←he,Nat.factorization_mul (by positivity) hd.ne',Finsupp.add_apply,
          Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h2'
        have := hs.natFactorization_le_one p
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hdp]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  obtain ⟨x,hx⟩ := hdvd
  have xp : 0 < x := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hx; omega
  refine ⟨d,x,hd,xp,by rw [←he,hx]; ring,?_⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,←hdelta]
  exact weight

def evens : List ℕ :=
  ((enumerate4 (2^36)).filter fun t => t%16 == 0).map (·/4)

def odds : List ℕ :=
  (enumerate4 (2^34)).filter fun t => t%2 == 1

theorem mem_evens {e : ℕ} (he : 0 < e) (hb : e < 2^34) (g : Good e) (h4 : 4 ∣ e) :
    e ∈ evens := by
  have hf : Nat.Full 4 (4*e) := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases h : p=2
    · subst p; omega
    have hn : ¬p ∣ 2 := fun d => h ((Nat.prime_two.dvd_iff_eq pp.ne_one).mp d).symm
    have hn' : ¬p ∣ 4 := fun d => hn (pp.dvd_of_dvd_pow (show p ∣ 2^2 from d))
    have hpe := (pp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hn'
    exact dvd_mul_of_dvd_right (g p pp h hpe) _
  exact List.mem_map.mpr ⟨4*e,List.mem_filter.mpr ⟨mem_enumerate4 (by omega)
    (by omega) hf,beq_iff_eq.mpr (by omega)⟩,by omega⟩

theorem mem_odds {t : ℕ} (ht : 0 < t) (hb : t < 2^34) (g : Good t) (h2 : ¬2 ∣ t) :
    t ∈ odds :=
  List.mem_filter.mpr ⟨mem_enumerate4 ht hb (good_full g h2),beq_iff_eq.mpr (by omega)⟩

def distance (t e : ℕ) := t-e+(e-t)

structure Possible (t e : ℕ) : Prop where
  cap : t+e < 2^34
  gap : min t e < 2^30
  cop : (t+e).Coprime (distance t e)
  left : Nat.Full 2 (t+e)
  right : Nat.Full 2 (distance t e)
  shape : ∃ d x : ℕ, 0 < d ∧ 0 < x ∧ t+e = d^3*x^2 ∧ (t+e)*d^2 < 2^37

def Finite : Prop := ∀ t ∈ odds, ∀ e ∈ evens, Possible t e → False

private theorem halves_good {a u v S D : ℕ} (ha : 0 < a) (fa : Nat.Full 4 a)
    (co : u.Coprime v) (he : a = S*D*4) (hs : S+D = u) (hd : D+v=S) :
    Good S ∧ Good D := by
  have hg : Good a := fun p hp _ dvd => fa p (Nat.mem_primeFactors.mpr ⟨hp,dvd,ha.ne'⟩)
  rw [he] at hg
  have hsd := good_left hg (by
    intro p hp h2 _ h4
    exact h2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^2 from h4))).symm)
  exact good_pair hsd (by
    intro p hp _ ps pd
    have pu : p ∣ u := hs ▸ Nat.dvd_add ps pd
    have pv : p ∣ v := (Nat.dvd_add_iff_right pd).mpr (by rwa [hd])
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes co pu pv))

theorem reduce {a u v : ℕ} (cert : Finite)
    (ha : 0 < a) (hv : 0 < v) (co : u.Coprime v)
    (fa : Nat.Full 4 a) (fv : Nat.Full 4 (v^2)) (fu : Nat.Full 4 (u^2))
    (eq : a + v^2 = u^2) (ev : 2 ∣ a)
    (caps : u < 2^34 ∧ u-v < 2^31)
    (weight : u^2 * delta780 (u^2)^2 < 2^74) : False := by
  have hlt : v < u := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have ho : ¬2 ∣ u := by
    intro h
    have hm : 2 ∣ u^2 := h.trans (dvd_pow_self _ (by decide))
    have hn : 2 ∣ v^2 := by omega
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes co h
      (Nat.prime_two.dvd_of_dvd_pow hn))
  have ho' : ¬2 ∣ v := by
    intro h
    have hm : 2 ∣ v^2 := h.trans (dvd_pow_self _ (by decide))
    have hn : 2 ∣ u^2 := by omega
    exact ho (Nat.prime_two.dvd_of_dvd_pow hn)
  let S := (u+v)/2
  let D := (u-v)/2
  have hs : S+D=u := by unfold S D;omega
  have hd : D+v=S := by unfold S D;omega
  have he : a = S*D*4 := by
    have h : S*D*4+v^2=u^2 := by rw [←hs,←hd]; ring
    omega
  obtain ⟨gs,gd⟩ := halves_good ha fa co he hs hd
  have h4 : 4 ∣ S*D := by have := full_even_sixteen780 ha fa ev; omega
  have hshape := root_shape (show 0 < u by omega) fu weight
  have hgap : D < 2^30 := by unfold D; omega
  have hdp : 0 < D := by omega
  have hp : 0 < S := by omega
  by_cases odd : 2 ∣ S
  · have dodd : ¬2 ∣ D := by omega
    have h4s := ((Nat.prime_two.coprime_iff_not_dvd.mpr dodd).pow_left 2).dvd_of_dvd_mul_right h4
    apply cert D (mem_odds hdp (by omega) gd dodd) S (mem_evens hp (by omega) gs h4s)
    have hu : D+S=u := by omega
    have hv' : distance D S = v := by unfold distance; omega
    exact ⟨by omega,by omega,by rwa [hu,hv'],by rw [hu];exact root_full fu,
      by rw [hv'];exact root_full fv,by rw [hu];exact hshape⟩
  · have h4d := ((Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left 2).dvd_of_dvd_mul_right
      (show 4 ∣ D*S by rwa [mul_comm])
    apply cert S (mem_odds hp (by omega) gs odd) D (mem_evens hdp (by omega) gd h4d)
    have hv' : distance S D = v := by unfold distance; omega
    exact ⟨by omega,by omega,by rwa [hs,hv'],by rw [hs];exact root_full fu,
      by rw [hv'];exact root_full fv,by rw [hs];exact hshape⟩

#print axioms reduce
end Erdos939.SquarePair
