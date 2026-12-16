module
public import DirectionFinite
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape Real
open scoped Classical
variable {u v T : ℕ} {h : ℝ}

private lemma pair_cost {R : Finset Qbar} (lo : 0 < R.card) (hi : R.card ≤ 2) :
    square.delta + max 0 (log ((square.n:ℝ)*R.card/2) + budget four.q) ≤ log 2 := by
  have ht : log ((square.n:ℝ)*R.card/2) ≤ log 2 := by
    simp only [n, Nat.cast_ofNat]
    exact log_le_log (by positivity) (by linarith only [show (R.card:ℝ) ≤ 2 by exact_mod_cast hi])
  have hq : log 2 + budget four.q ≤ 0 := by
    simp [budget,q]
    beal_num
  rw [max_eq_left (by linarith only [ht,hq]),add_zero]
  norm_num [delta, Shape.e]
  rw [show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]

theorem dir_estimate (g : Global Shape.Local)
    (hv : 0 < v) (lt : v < u) (co : u.Coprime v)
    (fu : Full 4 (u^2)) (fv : Full 4 (v^2)) (ft : Full 4 T)
    (eq : T = (u+v)*(u-v)) (ev : 2 ∣ T) (tl : Toll (T.factorization 2) h)
    (big : 9 ≤ log (u+v:ℕ)) :
    0.6999 * log (u+v:ℕ) + 0.3927 * log (u-v:ℕ) ≤ log (u+v:ℕ) + (1+h)*log 2 := by
  have hu := hv.trans lt
  obtain ⟨w,hw⟩ := square.exists_root Qbar
  let r := -(u:Qbar)/v
  let R : Finset Qbar := {r,r⁻¹}
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hu.ne')) (by exact_mod_cast hv.ne')
  have hr' : r ≠ 1 := by
    intro e
    have j := (div_eq_one_iff_eq (by exact_mod_cast hv.ne' : (v:Qbar) ≠ 0)).mp e
    have : (u:Qbar)+v = 0 := by rw [← j]; ring
    have : u+v = 0 := by exact_mod_cast this
    omega
  have hr'' : r ≠ -1 := by
    intro e
    have j := (div_eq_iff (by exact_mod_cast hv.ne' : (v:Qbar) ≠ 0)).mp e
    rw [neg_one_mul,neg_inj] at j
    have : u=v := by exact_mod_cast j
    omega
  have avoid : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    intro z hz
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hr,hr',hr''⟩
    · simpa [inv_eq_iff_eq_inv] using And.intro hr (And.intro hr' hr'')
  have stable : inverseStable w R := by
    intro z hz σ
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hz
    have k : σ r = r := by simp [r]
    rcases hz with rfl|rfl <;> simp [k,R]
  have card : R.card ≤ 2 := Finset.card_le_two
  have mem : r ∈ R := by simp [R]
  have lo : 0 < R.card := Finset.card_pos.mpr ⟨r,mem⟩
  have sum := (((HasPrimeSum.factorization (u+v)).const_mul 0.6999).add
      ((HasPrimeSum.factorization (u-v)).const_mul 0.3927)).sub (HasPrimeSum.two.const_mul h)
  have bnd := g square w R (fun _ : Unit => -(u:Qbar)) (fun _ => (v:Qbar)) four.q
    (log (u+v:ℕ)) _ _ hw stable avoid (fun _ => mem) four.one_lt_q sum.fin
    HasPrimeSum.zero.fin (by intros; simp [n]) (by
      intro p σ
      have e := dir_finite p hv lt co fu fv ft eq ev tl
      refine ⟨fun _ => 0.6999*((u+v).factorization p.val : ℝ) + 0.3927*((u-v).factorization p.val : ℝ) - h * (if p.val = 2 then 1 else 0),fun _ => ?_,?_⟩
      · rw [map_neg,map_natCast,map_natCast]
        exact ⟨e.1,e.2.le⟩
      · simp [e.2]) (by rwa [HasPrimeSum.zero.eq,add_zero])
  rw [sum.eq] at bnd
  linarith only [bnd,pair_cost lo card]

theorem dir_bits (g : Global Shape.Local)
    (hv : 0 < v) (lt : v < u) (co : u.Coprime v)
    (fu : Full 4 (u^2)) (fv : Full 4 (v^2)) (ft : Full 4 T)
    (eq : T = (u+v)*(u-v)) (ev : 2 ∣ T) (tl : Toll (T.factorization 2) h)
    {R : ℝ} {m : ℕ} (rp : 0 < R)
    (top : ((u+v:ℕ):ℝ)^2 ≤ R*T) (m0 : 26 ≤ m)
    (budget : (1+h)*log 2 + 0.3464*log R < 0.0463*(m*log 2)) :
    T < 2^m := by
  by_contra! ge
  have tp : 0 < T := by rw [eq]; exact Nat.mul_pos (by omega) (by omega)
  have dp : 0 < u-v := by omega
  have sp : 0 < u+v := by omega
  have low : m * log 2 ≤ log T := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast ge)
  have low' : 26 * log 2 ≤ (m:ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast m0) (by positivity)
  have hi := log_le_log (by positivity : 0 < ((u+v:ℕ):ℝ)^2) top
  rw [log_pow,log_mul rp.ne' (by positivity)] at hi
  norm_num only [Nat.cast_ofNat] at hi
  have e : log T = log (u+v:ℕ) + log (u-v:ℕ) := by
    rw [eq,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have small : log (u-v:ℕ) ≤ log (u+v:ℕ) :=
    log_le_log (by positivity) (by exact_mod_cast (show u-v ≤ u+v by omega))
  have big : 9 ≤ log (u+v:ℕ) := by linarith only [e,small,low,low',log_two_gt_d9]
  have b := dir_estimate g hv lt co fu fv ft eq ev tl big
  linarith only [b,e,low,hi,budget]

end OAI.NumberTheory.Beal.Cyclic.Fiber
