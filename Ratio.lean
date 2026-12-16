module
public import Weighted
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
variable {T U V K m : ℕ}

/-- Applies to any of the three orientations. The ratio R bounds
    (sqrt U + sqrt V)^2 / T. -/
theorem weighted_ratio (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (bon : Bonus T K) {R : ℝ} (rl : 1 ≤ R)
    (top : (√(U:ℝ)+√(V:ℝ))^2 ≤ R*T)
    (m0 : 60 ≤ m)
    (budget : log R / 2 + 2.020 < 0.04622*(m*log 2)) :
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
  have low' : 60 * log 2 ≤ (m:ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast m0) (by positivity)
  have big : 9 ≤ (log R + log T)/2 := by
    linarith only [low,low',hs,log_two_gt_d9,log_nonneg rl]
  have hi : log (√(U:ℝ) + √(V:ℝ)) ≤ (log R + log T)/2 := by
    rw [← log_mul rp.ne' (by positivity), ← log_sqrt (by positivity)]
    exact log_le_log (by positivity) (le_sqrt_of_sq_le top)
  have b := weighted global h fT fU fV bon big hi
  linarith only [b,low,budget]

theorem weighted_middle (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : V = U + T) (le : U ≤ T) (bon : Bonus T K) :
    T*K^2 < 2^91 := by
  refine weighted_ratio global h fT fU fV bon (R := 59/10) (by norm_num)
    ?_ (by norm_num) (by push_cast; beal_num)
  have l : (U:ℝ) ≤ T := by exact_mod_cast le
  have e : (V:ℝ) = U + (T:ℝ) := by exact_mod_cast eq
  linarith only [sq_nonneg (7*√(V:ℝ)-10*√(U:ℝ)),
    sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V), l,e,Nat.cast_nonneg (α:=ℝ) T]

end OAI.NumberTheory.Beal.Cyclic.Fiber
