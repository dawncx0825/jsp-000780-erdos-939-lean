module
public import DirectionLocal
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape Real
variable {p : Nat.Primes} {u v T : ℕ}

private def ordP (p : Nat.Primes) (u : ℕ) : ℝ := u.factorization p.val

private lemma exact0 (p : Nat.Primes) {u : ℕ} (hu : 0 < u) :
    JExact (u:PadicAlgCl p.val) (ordP p u) (ordP p u - 1) := by
  rw [ordP, Nat.factorization_def u p.property]
  exact .natCast hu.ne'

private lemma sep (p : Nat.Primes) {u : ℕ} (fu : Full 4 (u^2)) :
    ordP p u = 0 ∨ 2 ≤ ordP p u := by
  unfold ordP
  by_cases e : p.val ∣ u
  · have h := fu _ p.property (dvd_pow e (by decide))
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
    right
    exact_mod_cast (show 2 ≤ u.factorization p.val by omega)
  · left
    rw [Nat.factorization_eq_zero_of_not_dvd e,Nat.cast_zero]

private lemma min0 (p : Nat.Primes) (hu : 0 < u) (hv : 0 < v) (co : u.Coprime v) :
    min (ordP p u) (ordP p v) = 0 := by
  unfold ordP
  rw [← Nat.cast_min]
  change ((((u.factorization ⊓ v.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd hu.ne' hv.ne', co.gcd_eq_one]
  simp

private lemma inactive_dir (hu : 0 < u) (hv : 0 < v)
    (fu : Full 4 (u^2)) (fv : Full 4 (v^2)) (co : u.Coprime v)
    (hp : p.val ≠ 2) :
    square.Local p four.q (-(u:PadicAlgCl p.val)/v) 0 := by
  have hu' := exact0 p hu
  have hv' := exact0 p hv
  have cm := min0 p hu hv co
  have hw : square.wild p.val = 0 := by simp [wild,n,hp]
  by_cases e : ordP p u = 0 ∧ ordP p v = 0
  · rw [e.1] at hu'
    rw [e.2] at hv'
    have h := ((JBound.natCast u).exact hu'.val).neg.div ((JBound.natCast v).exact hv'.val)
    simp only [sub_zero, mul_zero, neg_zero, add_zero, min_self] at h
    refine .inactive (D:=0) (by simpa using h) (le_refl _) ?_
    simp [vd,hw]
  · refine .inactive (hu'.neg.div_loss hv') (by norm_num) ?_
    have hi : 2 ≤ |ordP p u - ordP p v| := by
      rcases le_total (ordP p u) (ordP p v) with l|l
      · rw [min_eq_left l] at cm
        rw [abs_of_nonpos (by linarith)]
        linarith [((sep p fv).resolve_left (fun k => e ⟨cm,k⟩))]
      · rw [min_eq_right l] at cm
        rw [abs_of_nonneg (by linarith)]
        linarith [((sep p fu).resolve_left (fun k => e ⟨k,cm⟩))]
    simp [vd,hw,n]
    linarith

theorem dir_finite (p : Nat.Primes) {h : ℝ}
    (hv : 0 < v) (lt : v < u) (co : u.Coprime v)
    (fu : Full 4 (u^2)) (fv : Full 4 (v^2)) (ft : Full 4 T)
    (eq : T = (u+v)*(u-v)) (ev : 2 ∣ T) (tl : Toll (T.factorization 2) h) :
    square.Local p four.q (-(u:PadicAlgCl p.val)/v)
      (0.6999*((u+v).factorization p.val : ℝ) + 0.3927*((u-v).factorization p.val : ℝ)
        - h * (if p.val = 2 then 1 else 0)) ∧
    square.padMin (-(u:PadicAlgCl p.val)) v = 0 := by
  have hu := hv.trans lt
  have dp : 0 < u-v := by omega
  have sp : 0 < u+v := by omega
  have em : T.factorization p.val = (u+v).factorization p.val+(u-v).factorization p.val := by
    rw [eq,Nat.factorization_mul sp.ne' dp.ne',Finsupp.add_apply]
  constructor
  · by_cases e : p.val ∣ T
    · have nd : ¬p.val ∣ v := by
        intro pv
        have pu : p.val ∣ u := by
          rw [eq] at e
          rcases p.property.dvd_mul.mp e with g|g
          · exact (Nat.dvd_add_iff_left pv).mpr g
          · simpa [Nat.sub_add_cancel lt.le] using Nat.dvd_add g pv
        exact p.property.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd pu pv)
      have hy := exact0 p hv
      rw [show ordP p v = 0 by simp [ordP, Nat.factorization_eq_zero_of_not_dvd nd]] at hy
      have nz := hy.val.ne
      let r := -(u:PadicAlgCl p.val)/v
      have hs : JExact (r - ε true) (ordP p (u+v)) (ordP p (u+v)-1) := by
        have q := ((exact0 p sp).neg.div_loss hy)
        rw [sub_zero] at q
        rw [show r - ε true = -((u+v:ℕ):PadicAlgCl p.val)/v by
          simp [r,ε];field_simp;ring]
        exact q
      have hd : JExact (r - ε false) (ordP p (u-v)) (ordP p (u-v)-1) := by
        have q := ((exact0 p dp).neg.div_loss hy)
        rw [sub_zero] at q
        rw [show r - ε false = -((u-v:ℕ):PadicAlgCl p.val)/v by
          simp [r,ε,Nat.cast_sub lt.le];field_simp;ring]
        exact q
      have z := hd.val.bound.sub_min hs.val.bound
      rw [show r - ε false - (r - ε true) = 2 by simp [ε];ring] at z
      have z' := (VExact.two (p:=p.val)).bound_iff.mp z
      refine directional hs hd (em ▸ ft _ p.property e) ?_ ?_
      · unfold ordP at z'
        rw [min_comm,← Nat.cast_min] at z'
        split_ifs at * <;> exact_mod_cast z'
      · intro h2
        rw [h2] at em ⊢
        rw [← em]
        exact tl
    · have hp : p.val ≠ 2 := by intro t; rw [t] at e; contradiction
      have z := Nat.factorization_eq_zero_of_not_dvd e
      have h1 : (u+v).factorization p.val = 0 := by omega
      have h2 : (u-v).factorization p.val = 0 := by omega
      simpa [h1,h2,hp] using inactive_dir (p:=p) hu hv fu fv co hp
  · rw [padMin,(exact0 p hu).neg.padVal,(exact0 p hv).padVal,min0 p hu hv co,mul_zero]

end OAI.NumberTheory.Beal.Cyclic.Fiber
