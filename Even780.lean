import Finish780
import Strong

namespace Erdos939
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real

def cDepth780 (c : ℕ) : ℕ :=
  if 128 ∣ c then 56 else if 64 ∣ c then 57 else if 32 ∣ c then 59 else 62

def bDepth780 (b : ℕ) : ℕ :=
  if 128 ∣ b then 73 else if 64 ∣ b then 74 else if 32 ∣ b then 76 else 79

def saving780 (b : ℕ) : ℕ := if 64 ∣ b then 17 else if 32 ∣ b then 15 else 12

def bBand780 (m b : ℕ) := max 52 (m - saving780 b)

private theorem gain780 {b : ℕ} (hb : 0 < b) :
    ∃ δ : ℝ, Extra (b.factorization 2) δ ∧ (saving780 b : ℝ) * 0.04622 ≤ δ := by
  unfold saving780
  split
  · rename_i h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mp (show 2^6 ∣ b from h)
    exact ⟨0.790, .inr (.inr (.inl ⟨hd,le_rfl⟩)), by norm_num⟩
  split
  · rename_i h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mp (show 2^5 ∣ b from h)
    exact ⟨0.700, .inr (.inl ⟨hd,le_rfl⟩), by norm_num⟩
  · exact ⟨0.578, .inl le_rfl, by norm_num⟩

variable {a b n m : ℕ}

private theorem orientEven (ha : 0 < a) (hab : a < b) (co : Nat.Coprime a b) :
    PrimitiveSum a b (a+b) :=
  ⟨ha, ha.trans hab, by omega, co, Nat.coprime_add_self_right.mpr co.symm,
      Nat.coprime_self_add_right.mpr co, .inr (.inr rfl)⟩

theorem even_c780 (g : Global Shape.Local) (ha : 0 < a) (hab : a < b)
    (co : Nat.Coprime a b) (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (ev : 2 ∣ a+b) : (a+b)*delta780 (a+b)^2 < 2^cDepth780 (a+b) := by
  have h := orientEven ha hab co
  have f := toValuation ha fa
  have j := toValuation h.b_pos fb
  have k := toValuation h.c_pos fc
  have bonus := delta780_bonus h.c_pos fc
  unfold cDepth780
  split
  · rename_i hd
    exact weighted_c_even7 g h.cab k f j rfl bonus ev
      ((Nat.prime_two.pow_dvd_iff_le_factorization h.c_pos.ne').mp hd)
  split
  · rename_i hd
    exact weighted_c_even6 g h.cab k f j rfl bonus ev
      ((Nat.prime_two.pow_dvd_iff_le_factorization h.c_pos.ne').mp hd)
  split
  · rename_i hd
    exact weighted_c_even5 g h.cab k f j rfl bonus ev
      ((Nat.prime_two.pow_dvd_iff_le_factorization h.c_pos.ne').mp hd)
  · exact weighted_c_even g h.cab k f j rfl bonus ev

theorem even_b780 (g : Global Shape.Local) (ha : 0 < a) (hab : a < b)
    (co : Nat.Coprime a b) (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (ev : 2 ∣ b) : b*delta780 b^2 < 2^bDepth780 b := by
  have h := orientEven ha hab co
  have f := toValuation ha fa
  have j := toValuation h.b_pos fb
  have k := toValuation h.c_pos fc
  have bonus := delta780_bonus h.b_pos fb
  unfold bDepth780
  split
  · rename_i hd
    exact weighted_middle_even7 g h.bac j f k rfl hab.le bonus ev
      ((Nat.prime_two.pow_dvd_iff_le_factorization h.b_pos.ne').mp hd)
  split
  · rename_i hd
    exact weighted_middle_even6 g h.bac j f k rfl hab.le bonus ev
      ((Nat.prime_two.pow_dvd_iff_le_factorization h.b_pos.ne').mp hd)
  split
  · rename_i hd
    exact weighted_middle_even5 g h.bac j f k rfl hab.le bonus ev
      ((Nat.prime_two.pow_dvd_iff_le_factorization h.b_pos.ne').mp hd)
  · exact weighted_middle_even g h.bac j f k rfl hab.le bonus ev

theorem even_band780 {R : ℝ} (g : Global Shape.Local)
    (ha : 0 < a) (hab : a < b) (co : Nat.Coprime a b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (ev : 2 ∣ b) (table : Band n m R) (le : n*a ≤ b) :
    b*delta780 b^2 < 2^bBand780 m b := by
  have h := orientEven ha hab co
  have top := table.top a b ((a+b : ℕ) : ℝ) (by simp) (by exact_mod_cast le)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨δ,raise,hδ⟩ := gain780 h.b_pos
  refine weighted_ratio_even g h.bac (toValuation h.b_pos fb) (toValuation ha fa)
    (toValuation h.c_pos fc) (delta780_bonus h.b_pos fb) ev raise table.rl top
    (le_max_left _ _) ?_
  have hmb : (m:ℝ) ≤ (bBand780 m b : ℝ) + (saving780 b : ℝ) := by
    exact_mod_cast (show m ≤ bBand780 m b + saving780 b by unfold bBand780; omega)
  have hp : 0 ≤ log 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hmb hp,mul_le_mul_of_nonneg_right hδ hp,table.budget]

def evenLimit780 (a b : ℕ) := min (bDepth780 b) (bBand780 (exponent780 a b) b)

theorem even_limit780 (g : Global Shape.Local) (ha : 0 < a) (hab : a < b)
    (co : Nat.Coprime a b) (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b))
    (ev : 2 ∣ b) : b*delta780 b^2 < 2^evenLimit780 a b := by
  have h := even_b780 g ha hab co fa fb fc ev
  have h2 : b*delta780 b^2 < 2^bBand780 (exponent780 a b) b := by
    unfold exponent780
    split
    · exact even_band780 g ha hab co fa fb fc ev band1155 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band288 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band128 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band64 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band32 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band16 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band8 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band4 (by assumption)
    split
    · exact even_band780 g ha hab co fa fb fc ev band2 (by assumption)
    · refine Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) ?_)
      unfold bBand780 bDepth780 saving780
      split_ifs <;> omega
  unfold evenLimit780
  rcases le_total (bDepth780 b) (bBand780 (exponent780 a b) b) with hle|hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]
#print axioms even_limit780
#print axioms even_c780
end Erdos939
