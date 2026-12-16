module

/- Adapted from openai/math d8a83e95, Cyclic/FiberGlobal and Cyclic/Rational.
   The only change in the global step is choosing M and j separately at each prime. -/
public import WildLocal
public import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
variable {F : Fiber} {M j : ℝ}

private lemma sum_loss_wild (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type}

variable {X Y : ι → Qbar}

private def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

private lemma Family.avoidsWild (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma envelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.avoidsWild i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

private lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private structure Roots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)

private lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]


private def InputWith (F : Fiber) {p : Nat.Primes} (X Y : PadicAlgCl p.val) (g : ℝ) : Prop :=
  (∃ M j g₀, F.Input M j X Y g₀) ∧
  ∀ r : PadicAlgCl p.val, r ^ F.k = X / Y →
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b

private lemma localPair (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.InputWith (p:=p) (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.2 _ (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  obtain ⟨_,_,_,hmin⟩ := inp.1
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, hmin.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

/-- Bound a sum of input gains across all primes. -/
private theorem boundFlex [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.InputWith (p:=p) (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (roots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss_wild
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

variable {T U V m u v : ℕ} {r : ℝ}

private def ν (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

private lemma ν_nonneg (p : Nat.Primes) (U : ℕ) : 0 ≤ ν p U :=
  Nat.cast_nonneg _

private lemma ν_order (p : Nat.Primes) (full : Full u U) :
    ν p U = 0 ∨ (u : ℝ) ≤ ν p U := by
  by_cases hd : p.val ∣ U
  · exact .inr (Nat.cast_le.mpr (full _ p.property hd))
  · left; simp [ν, Nat.factorization_eq_zero_of_not_dvd hd]

private lemma ν_min (p : Nat.Primes) (h : PrimitiveSum T U V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
  simp

private lemma pays_int (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Full u U) (nn : 0 ≤ r) (rate : 1 ≤ r*u + u / F.d) :
    F.Pays (X : PadicAlgCl p.val) (ν p U) (r * ν p U) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨ν_nonneg p U, one, ?_⟩
  rcases ν_order p full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · have := F.d_pos
    exact one.mono (sub_le_sub_left (rate.trans (by gcongr)) _)

private lemma signed (h : PrimitiveSum T U V) (full : Full m T) (hm : 2 ≤ m) :
    ∃ X Y : ℤ, X.natAbs = U ∧ Y.natAbs = V ∧ X - Y = T ∧ X ≠ -Y := by
  have ne : U ≠ V := by
    rintro rfl
    have u : U = 1 := by simpa using h.bc
    have t : T = 2 := by have := h.eqn; have := h.a_pos; omega
    rw [t] at full
    have lo := hm.trans (full 2 Nat.prime_two (dvd_refl _))
    simp [Nat.prime_two.factorization] at lo
  rcases h.eqn with e | e | e
  · exact ⟨U, -(V:ℤ), by omega⟩
  · exact ⟨U, V, by omega⟩
  · exact ⟨-(U:ℤ), -(V:ℤ), by omega⟩


variable {K : ℕ}

private lemma v5 : four.Valid 5 0.5675 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

private lemma v6 : four.Valid 6 0.5789 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

private lemma v7 : four.Valid 7 0.58584 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

private lemma chooseSlope (p : Nat.Primes) (fT : Full 4 T) (bon : Bonus T K) :
    ∃ L slope : ℝ, four.Valid L slope ∧ (ν p T = 0 ∨ L ≤ ν p T) ∧
       0.54622 * ν p T + 0.09244 * ν p K ≤ slope * ν p T := by
  have h := bon p.val p.property
  have hn := ν_nonneg p T
  rcases show K.factorization p.val = 0 ∨ K.factorization p.val = 1 ∨
      K.factorization p.val = 2 ∨ K.factorization p.val = 3 from by omega with e|e|e|e
  · refine ⟨_,_,valid_four,by simpa using ν_order p fT,?_⟩
    simp [ν,e]
    unfold ν at hn
    linarith only [hn]
  · have ht : 5 ≤ ν p T := by unfold ν; exact_mod_cast (show 5 ≤ T.factorization p.val by omega)
    refine ⟨_,_,v5,.inr ht,?_⟩
    unfold ν at *
    rw [e]
    push_cast
    linarith only [ht]
  · have ht : 6 ≤ ν p T := by unfold ν; exact_mod_cast (show 6 ≤ T.factorization p.val by omega)
    refine ⟨_,_,v6,.inr ht,?_⟩
    unfold ν at *
    rw [e]
    push_cast
    linarith only [ht]
  · have ht : 7 ≤ ν p T := by unfold ν; exact_mod_cast (show 7 ≤ T.factorization p.val by omega)
    refine ⟨_,_,v7,.inr ht,?_⟩
    unfold ν at *
    rw [e]
    push_cast
    linarith only [ht]

theorem weighted_even (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (bon : Bonus T K) (even : 2 ∣ T) {δ : ℝ} (raise : Extra (T.factorization 2) δ) {A : ℝ} (big : 9 ≤ A)
    (top : log (√(U:ℝ) + √(V:ℝ)) ≤ A) :
    0.54622 * log T + 0.09244 * log K + δ * log 2 ≤ A + 2.020 := by
  obtain ⟨X,Y,absX,absY,diff,opp⟩ := signed h fT (by norm_num)
  have fam : four.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by have := h.b_pos; omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by have := h.c_pos; omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by have := h.a_pos; omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun _ _ => by exact_mod_cast opp, by simp⟩
  refine le_trans ?_ (add_le_add_right expense_four A)
  refine boundFlex global fam
    ((((HasPrimeSum.factorization T).const_mul 0.54622).add
      ((HasPrimeSum.factorization K).const_mul 0.09244)).add (HasPrimeSum.two.const_mul δ)) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY, show 2/four.d = 1/2 by norm_num [d_four],
      ← sqrt_eq_rpow, ← sqrt_eq_rpow]
    exact top
  · intro p σ
    rw [map_intCast, map_intCast]
    obtain ⟨L,slope,hv,ord,le⟩ := chooseSlope p fT bon
    have inp : four.Input L slope (X : PadicAlgCl p.val) Y
        (0.54622 * ν p T + 0.09244 * ν p K) := by
      have hx := pays_int (F := four) p h.b_pos absX fU (le_refl 0) (by norm_num [d_four])
      have hy := pays_int (F := four) p h.c_pos absY fV (le_refl 0) (by norm_num [d_four])
      rw [zero_mul] at hx hy
      refine .mk hx hy (ν_min p h) ?_ ord le_rfl (by simpa using le)
      rw [← Int.cast_sub, diff, Int.cast_natCast, ν, Nat.factorization_def _ p.property]
      exact .natCast h.a_pos.ne'
    have plus : four.InputWith (p:=p) (X : PadicAlgCl p.val) Y
        (0.54622 * ν p T + 0.09244 * ν p K + δ * (if p.val = 2 then 1 else 0)) := by
      refine ⟨⟨L,slope,_,inp⟩,?_⟩
      intro r hr
      by_cases hp : p.val = 2
      · rw [ite_eq_left hp, mul_one]
        have hd : p.val ∣ T := hp.symm ▸ even
        have nd : ¬p.val ∣ V := fun d =>
          p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hd d)
        have hy := (pays_int (F := four) p h.c_pos absY fV (le_refl 0) (by norm_num [d_four])).one
        rw [show ν p V = 0 by simp [ν, Nat.factorization_eq_zero_of_not_dvd nd]] at hy
        refine wild_pair hp (by rw [hp]; exact raise) (fT _ p.property hd) (bon _ p.property).1 (bon _ p.property).2 hy ?_ hr
        rw [← Int.cast_sub, diff, Int.cast_natCast, Nat.factorization_def _ p.property]
        exact .natCast h.a_pos.ne'
      · rw [ite_eq_right hp,mul_zero,add_zero]
        exact inp.gain hv hr
    exact ⟨fun _ => _, fun _ => plus, by simp [ν]⟩

/-- Applies to any of the three orientations. The ratio R bounds
    (sqrt U + sqrt V)^2 / T. -/
theorem weighted_ratio_even (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (bon : Bonus T K) (even : 2 ∣ T) {δ : ℝ} (raise : Extra (T.factorization 2) δ) {R : ℝ} (rl : 1 ≤ R)
    (top : (√(U:ℝ)+√(V:ℝ))^2 ≤ R*T)
    (m0 : 52 ≤ m)
    (budget : log R / 2 + 2.020 - δ * log 2 < 0.04622*(m*log 2)) :
    T*K^2 < 2^m := by
  by_contra! ge
  have tp := h.a_pos
  have up := h.b_pos
  have rp : 0 < R := by linarith only [rl]
  have kp : 0 < K := by
    by_contra! e
    have kz : K = 0 := by omega
    simp [kz] at ge
  have low : m * log 2 ≤ log ((T*K^2:ℕ):ℝ) := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast ge)
  push_cast at low
  rw [log_mul (by positivity) (by positivity), log_pow] at low
  have hs := log_le_log (by positivity : 0 < (K:ℝ)^2)
    (show (K:ℝ)^2 ≤ T by exact_mod_cast bon.sq_le tp)
  rw [log_pow] at hs
  push_cast at low hs
  have low' : 52 * log 2 ≤ (m:ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast m0) (by positivity)
  have big : 9 ≤ (log R + log T)/2 := by
    linarith only [low,low',hs,log_two_gt_d9,log_nonneg rl]
  have hi : log (√(U:ℝ) + √(V:ℝ)) ≤ (log R + log T)/2 := by
    rw [← log_mul rp.ne' (by positivity), ← log_sqrt (by positivity)]
    exact log_le_log (by positivity) (le_sqrt_of_sq_le top)
  have b := weighted_even global h fT fU fV bon even raise big hi
  linarith only [b,low,budget]

theorem weighted_middle_even (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : V = U + T) (le : U ≤ T) (bon : Bonus T K) (even : 2 ∣ T) :
    T*K^2 < 2^79 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.578) (.inl le_rfl) (R := 59/10) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  have l : (U:ℝ) ≤ T := by exact_mod_cast le
  have e : (V:ℝ) = U + (T:ℝ) := by exact_mod_cast eq
  linarith only [sq_nonneg (7*√(V:ℝ)-10*√(U:ℝ)),
    sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V), l,e,Nat.cast_nonneg (α:=ℝ) T]


theorem weighted_c_even (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : T = U + V) (bon : Bonus T K) (even : 2 ∣ T) :
    T*K^2 < 2^62 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.578) (.inl le_rfl) (R := 2) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  rw [eq,Nat.cast_add]
  linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]

theorem weighted_middle_even5 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : V = U + T) (le : U ≤ T) (bon : Bonus T K) (even : 2 ∣ T) (depth : 5 ≤ T.factorization 2) :
    T*K^2 < 2^76 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.7) (.inr (.inl ⟨depth,by norm_num⟩)) (R := 59/10) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  have l : (U:ℝ) ≤ T := by exact_mod_cast le
  have e : (V:ℝ) = U + (T:ℝ) := by exact_mod_cast eq
  linarith only [sq_nonneg (7*√(V:ℝ)-10*√(U:ℝ)),
    sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V), l,e,Nat.cast_nonneg (α:=ℝ) T]


theorem weighted_c_even5 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : T = U + V) (bon : Bonus T K) (even : 2 ∣ T) (depth : 5 ≤ T.factorization 2) :
    T*K^2 < 2^59 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.7) (.inr (.inl ⟨depth,by norm_num⟩)) (R := 2) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  rw [eq,Nat.cast_add]
  linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]

theorem weighted_middle_even6 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : V = U + T) (le : U ≤ T) (bon : Bonus T K) (even : 2 ∣ T) (depth : 6 ≤ T.factorization 2) :
    T*K^2 < 2^74 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.79) (.inr (.inr (.inl ⟨depth,by norm_num⟩))) (R := 59/10) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  have l : (U:ℝ) ≤ T := by exact_mod_cast le
  have e : (V:ℝ) = U + (T:ℝ) := by exact_mod_cast eq
  linarith only [sq_nonneg (7*√(V:ℝ)-10*√(U:ℝ)),
    sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V), l,e,Nat.cast_nonneg (α:=ℝ) T]


theorem weighted_c_even6 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : T = U + V) (bon : Bonus T K) (even : 2 ∣ T) (depth : 6 ≤ T.factorization 2) :
    T*K^2 < 2^57 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.79) (.inr (.inr (.inl ⟨depth,by norm_num⟩))) (R := 2) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  rw [eq,Nat.cast_add]
  linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]

theorem weighted_middle_even7 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : V = U + T) (le : U ≤ T) (bon : Bonus T K) (even : 2 ∣ T) (depth : 7 ≤ T.factorization 2) :
    T*K^2 < 2^73 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.829) (.inr (.inr (.inr ⟨depth,by norm_num⟩))) (R := 59/10) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  have l : (U:ℝ) ≤ T := by exact_mod_cast le
  have e : (V:ℝ) = U + (T:ℝ) := by exact_mod_cast eq
  linarith only [sq_nonneg (7*√(V:ℝ)-10*√(U:ℝ)),
    sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V), l,e,Nat.cast_nonneg (α:=ℝ) T]


theorem weighted_c_even7 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : T = U + V) (bon : Bonus T K) (even : 2 ∣ T) (depth : 7 ≤ T.factorization 2) :
    T*K^2 < 2^56 := by
  refine weighted_ratio_even global h fT fU fV bon even (δ := 0.829) (.inr (.inr (.inr ⟨depth,by norm_num⟩))) (R := 2) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  rw [eq,Nat.cast_add]
  linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]


#print axioms weighted_c_even
#print axioms weighted_middle_even
#print axioms weighted_c_even7
#print axioms weighted_middle_even7
end OAI.NumberTheory.Beal.Cyclic.Fiber
