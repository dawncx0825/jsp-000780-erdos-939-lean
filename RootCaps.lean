module
public import DirBands
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape Real

variable {a b c u v K L : ℕ}

private theorem root_toll (g : Global Shape.Local)
    (h : PrimitiveSum a b c) (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (eq : c = a+b) (eu : u^2 = c) (ev : v^2 = b) (even : 2 ∣ a)
    (big : 9 ≤ log (u+v:ℕ)) :
    0.3927 * log (u-v:ℕ) ≤ 0.3001 * log (u+v:ℕ) + 1.493*log 2 := by
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => by have := h.b_pos; simp [e] at ev; omega)
  have lt : v < u := by
    by_contra! ho
    have := Nat.pow_le_pow_left ho 2
    have := h.a_pos
    omega
  have co : u.Coprime v := by
    have k := h.bc.symm
    rw [← eu,← ev] at k
    exact Nat.Coprime.of_dvd_left (dvd_pow_self u (by decide : 2 ≠ 0))
      (Nat.Coprime.of_dvd_right (dvd_pow_self v (by decide : 2 ≠ 0)) k)
  have e : a = (u+v)*(u-v) := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_comm v u, Nat.add_comm (u*v), Nat.add_sub_add_right, ← sq, ← sq, eu, ev, eq,
      Nat.add_sub_cancel]
  have z := dir_estimate g hv lt co (eu.symm ▸ fc) (ev.symm ▸ fb) fa e even
    (h:=0.493) (.inl le_rfl) big
  linarith only [z]

theorem root_cofactor (g : Global Shape.Local)
    (h : PrimitiveSum a b c) (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (eq : c = a+b) (eu : u^2 = c) (ev : v^2 = b) (even : 2 ∣ a)
    (hb : Bonus b K) (hc : Bonus c L) (large : 2^34 ≤ u) :
    K < 49 ∧ L < 8 := by
  have lt : v < u := by
    by_contra! ho
    have := Nat.pow_le_pow_left ho 2
    have := h.a_pos
    omega
  have dp : 0 < u-v := by omega
  have sp : 0 < u+v := by omega
  have cl : 2^68 ≤ c := by
    rw [← eu]
    exact Nat.pow_le_pow_left large 2
  have low : 34*log 2 ≤ log (u+v:ℕ) := by
    have x := log_le_log (by positivity : 0 < (2:ℝ)^34)
      (by exact_mod_cast (show 2^34 ≤ u+v by omega) : (2:ℝ)^34 ≤ ((u+v:ℕ):ℝ))
    rw [log_pow] at x
    exact_mod_cast x
  have big : 9 ≤ log (u+v:ℕ) := by linarith only [low,log_two_gt_d9]
  have z := root_toll g h fa fb fc eq eu ev even big
  have q : 4*(u-v) < u+v := by
    by_contra! ge
    have x := log_le_log (by positivity : 0 < ((u+v:ℕ):ℝ))
      (by exact_mod_cast ge : ((u+v:ℕ):ℝ) ≤ 4*((u-v:ℕ):ℝ))
    rw [log_mul (by norm_num) (by positivity)] at x
    have h4 : log 4 = 2 * log 2 := by
      have hh := log_pow (2:ℝ) 2
      norm_num at hh
      exact hh
    linarith only [x,z,low,h4,log_two_gt_d9]
  have low' : log 3 + 33*log 2 ≤ log (u+v:ℕ) := by
    have e : 3*2^33 ≤ u+v := by omega
    have x := log_le_log (by positivity : 0 < 3*(2:ℝ)^33)
      (by exact_mod_cast e : 3*(2:ℝ)^33 ≤ ((u+v:ℕ):ℝ))
    rw [log_mul (by norm_num) (by positivity),log_pow] at x
    exact_mod_cast x
  have q' : 20*(u-v) < u+v := by
    by_contra! ge
    have x := log_le_log (by positivity : 0 < ((u+v:ℕ):ℝ))
      (by exact_mod_cast ge : ((u+v:ℕ):ℝ) ≤ 20*((u-v:ℕ):ℝ))
    rw [log_mul (by norm_num) (by positivity)] at x
    have aux : 0.3927*log 20 + 1.493*log 2 < 0.0926*(log 3 + 33*log 2) := by beal_num
    linarith only [x,z,low',aux]
  have gap : 9*a ≤ 2*b := by
    have lo : 19*u ≤ 21*v := by omega
    have lo' := Nat.pow_le_pow_left lo 2
    rw [mul_pow,mul_pow,eu,ev,eq] at lo'
    omega
  have top : (√(a:ℝ)+√(c:ℝ))^2 ≤ 5/2*(b:ℝ) := by
    have l : 9*(a:ℝ) ≤ 2*b := by exact_mod_cast gap
    have e : (c:ℝ) = a + (b:ℝ) := by exact_mod_cast eq
    linarith only [sq_nonneg (3*√(c:ℝ)-7*√(a:ℝ)),
      sq_sqrt (Nat.cast_nonneg a),sq_sqrt (Nat.cast_nonneg c), l,e,Nat.cast_nonneg (α:=ℝ) b]
  have bk : b*K^2 < 2^78 := weighted_ratio g h.bac fb fa fc hb (by norm_num) top
    (by norm_num) (by push_cast; beal_num)
  have ck := weighted_c_lt g h.cab fc fa fb eq hc
  constructor
  · by_contra! ge
    have := Nat.mul_le_mul_left b (Nat.pow_le_pow_left ge 2)
    omega
  · by_contra! ge
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left ge 2)
    omega

theorem diff_cap (g : Global Shape.Local)
    (h : PrimitiveSum a b c) (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (eq : c = a+b) (eu : u^2 = c) (ev : v^2 = b) (even : 2 ∣ a)
    (small : u < 2^34) : u-v < 2^31 := by
  by_contra! ge
  have lt : v < u := by omega
  have low : 31*log 2 ≤ log (u-v:ℕ) := by
    have x := log_le_log (by positivity : 0 < (2:ℝ)^31)
      (by exact_mod_cast ge : (2:ℝ)^31 ≤ ((u-v:ℕ):ℝ))
    rw [log_pow] at x
    exact_mod_cast x
  have hi : log (u+v:ℕ) ≤ 35*log 2 := by
    have sp : 0 < u+v := by omega
    have x := log_le_log (by positivity : 0 < ((u+v:ℕ):ℝ))
      (by exact_mod_cast (show u+v ≤ 2^35 by omega) : ((u+v:ℕ):ℝ) ≤ (2:ℝ)^35)
    rw [log_pow] at x
    exact_mod_cast x
  have dp : 0 < u-v := by omega
  have le : log (u-v:ℕ) ≤ log (u+v:ℕ) :=
    log_le_log (by positivity) (by exact_mod_cast (show u-v ≤ u+v by omega))
  have z := root_toll g h fa fb fc eq eu ev even (by linarith only [low,le,log_two_gt_d9])
  linarith only [low,hi,z,log_two_gt_d9]

#print axioms root_cofactor
#print axioms diff_cap
end OAI.NumberTheory.Beal.Cyclic.Fiber
