module
public import Ratio
import OAI.NumberTheory.Beal.Numerics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
variable {a b c K L m n : ℕ}

structure Band (n m : ℕ) (R : ℝ) : Prop where
  rl : 1 ≤ R
  m0 : 60 ≤ m
  budget : log R / 2 + 2.020 < 0.04622*(m*log 2)
  top : ∀ u v w : ℝ, w = u + v → n*u ≤ v → 0 ≤ u → 0 ≤ v → 0 ≤ w →
    (√u + √w)^2 ≤ R*v

private theorem makeBand {R d : ℝ} (dp : 0 < d) (rl : 1 ≤ R)
    (m0 : 60 ≤ m)
    (budget : log R / 2 + 2.020 < 0.04622*(m*log 2))
    (p : 0 < n) (test : (d+1)*(d+1+n) ≤ R*d*n) : Band n m R := by
  refine ⟨rl,m0,budget,?_⟩
  intro u v w e l hu hv hw
  apply le_of_mul_le_mul_left _ (show 0 < d*(n:ℝ) by positivity)
  have t := mul_le_mul_of_nonneg_right test hv
  have q := mul_le_mul_of_nonneg_left l (sq_nonneg (d+1))
  have r := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (d*√u-√w))
  rw [e] at r ⊢
  simp only [add_sq, sub_sq, mul_pow, sq_sqrt hu, sq_sqrt (add_nonneg hu hv)] at r ⊢
  linarith only [t,q,r]

theorem both {R : ℝ} (global : Global Shape.Local)
    (h : PrimitiveSum a b c) (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (eq : c = a + b) (le : n*a ≤ b) (bon : Bonus b K) (con : Bonus c L)
    (table : Band n m R) : b*K^2 < 2^m ∧ c*L^2 < 2^m := by
  have ht := table.top a b c (by exact_mod_cast eq) (by exact_mod_cast le)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨weighted_ratio global h.bac fb fa fc bon table.rl ht table.m0 table.budget,
    weighted_ratio global h.cab fc fa fb con table.rl ?_ table.m0 table.budget⟩
  have bc : (b:ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have hl : 0 ≤ R := le_trans zero_le_one table.rl
  exact le_trans (pow_le_pow_left₀ (by positivity) (add_le_add_right (sqrt_le_sqrt bc) _) 2)
    (ht.trans (mul_le_mul_of_nonneg_left bc hl))

theorem band2 : Band 2 84 (15/4) := by
  refine makeBand (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band4 : Band 4 79 (21/8) := by
  refine makeBand (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band8 : Band 8 74 (2) := by
  refine makeBand (d := 3) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band16 : Band 16 71 (105/64) := by
  refine makeBand (d := 4) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band32 : Band 32 69 (91/64) := by
  refine makeBand (d := 6) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band64 : Band 64 67 (657/512) := by
  refine makeBand (d := 8) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band128 : Band 128 66 (105/88) := by
  refine makeBand (d := 11) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band288 : Band 288 65 (9/8) := by
  refine makeBand (d := 17) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

theorem band1155 : Band 1155 64 (35/33) := by
  refine makeBand (d := 34) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; beal_num) (by norm_num) (by norm_num)

end OAI.NumberTheory.Beal.Cyclic.Fiber
