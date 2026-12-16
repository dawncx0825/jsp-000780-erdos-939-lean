import Close780
import Gap780

namespace Erdos939
open OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

/-- A single bound for both weighted quantities, selected by b/a. -/
def exponent780 (a b : ℕ) : ℕ :=
  if 1155*a ≤ b then 64 else
  if 288*a ≤ b then 65 else
  if 128*a ≤ b then 66 else
  if 64*a ≤ b then 67 else
  if 32*a ≤ b then 69 else
  if 16*a ≤ b then 71 else
  if 8*a ≤ b then 74 else
  if 4*a ≤ b then 79 else
  if 2*a ≤ b then 84 else 91

theorem selected_bound780 {a b : ℕ} (g : Global Shape.Local)
    (ha : 0 < a) (hab : a < b) (co : Nat.Coprime a b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fc : Nat.Full 4 (a+b)) :
    (a+b)*delta780 (a+b)^2 < 2^exponent780 a b ∧ b*delta780 b^2 < 2^exponent780 a b := by
  unfold exponent780
  split
  · exact weighted_band g ha hab co fa fb fc band1155 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band288 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band128 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band64 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band32 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band16 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band8 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band4 (by assumption)
  split
  · exact weighted_band g ha hab co fa fb fc band2 (by assumption)
  · obtain ⟨wc,wb⟩ := weighted_bound g ha hab co fa fb fc
    exact ⟨wc.trans_le (by decide),wb⟩

/-- This is a finite statement. The only two outer lists are fixed.
The tests in the body can be dropped selectively by an exclusion proof. -/
def Certificate780 : Prop :=
  ∀ a ∈ enumerate4 (2^73), ∀ c ∈ enumerate4Weighted (2^74),
    let b := c - a
    let m := exponent780 a b
    0 < a → a < b → a.Coprime b →
    b*(a.gcd 240 + 1)^2 < 2^m →
    b ∈ enumerate4Joint (2^74) (2^m) →
    c ∈ enumerate4Weighted (2^m) → False

theorem no_triple780 (g : Global Shape.Local) (cert : Certificate780) : ¬ Triple := by
  rintro ⟨a,b,ha,hab,co,fa,fb,fc⟩
  have hb := ha.trans hab
  have hc : 0 < a+b := by omega
  obtain ⟨wc,_⟩ := weighted_bound g ha hab co fa fb fc
  have dc := delta780_pos hc
  have hc' := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) wc
  obtain ⟨wc',wb'⟩ := selected_bound780 g ha hab co fa fb fc
  have gap := weighted_gap780 ha hb co fa hc' wb' wc'
  have rule := cert a (mem_enumerate4 ha (by omega) fa) (a+b)
    (mem_enumerate4Weighted hc wc fc)
  dsimp only at rule
  rw [Nat.add_sub_cancel_left] at rule
  exact rule ha hab co gap (mem_enumerate4Joint hb (by omega) wb' fb)
    (mem_enumerate4Weighted hc wc' fc)

theorem negative780 (g : Global Shape.Local) (cert : Certificate780) :
    ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) :=
  fun h => no_triple780 g cert (main_iff_triple.mp h)

#print axioms selected_bound780
#print axioms no_triple780
#print axioms negative780
end Erdos939
