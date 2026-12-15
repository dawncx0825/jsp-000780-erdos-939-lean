import Conditional780
import Classification780

/-! Public mathematical statements for the route with native computation. -/
namespace Erdos939

theorem erdos_939 : ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) :=
  negativeWithCompiler

theorem noFourFullTriple : ¬ Triple :=
  fun h => erdos_939 (main_iff_triple.mpr h)

theorem existenceClassification (r : ℕ) (hr : 4 ≤ r) :
    (Erdos939Sums r).Nonempty ↔ 5 ≤ r :=
  classification780 noFourFullTriple r hr

theorem noPrimitivePair {r a b c : ℕ} (hr : 4 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b) (eq : a+b=c)
    (fa : Nat.Full r a) (fb : Nat.Full r b) (fc : Nat.Full r c) : False :=
  noPair780 noFourFullTriple hr ha hb co eq fa fb fc

#print axioms erdos_939
#print axioms noFourFullTriple
#print axioms existenceClassification
#print axioms noPrimitivePair
#print axioms abundantSums
#print axioms not_all_finite780
end Erdos939
