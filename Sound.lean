import Basis
import Batch
import Labels74

namespace Erdos939.Folded
open Erdos939.Diff Erdos939.Large0
theorem probe_ok {rev : Bool} {a b i bits : Nat} {tree : Tree}
    (h : probe rev a tree bits = true) (loc : locate b tree i = true)
    (live : bits.testBit i = true) :
    (if rev then filterPair b a else filterPair a b) = true := by
  induction tree generalizing bits i with
  | leaf ys =>
    simp only [probe,Bool.or_eq_true,Nat.beq_eq] at h
    rcases h with rfl|h
    · simp at live
    have hb : b ∈ ys := by simpa [locate] using loc
    exact List.all_eq_true.mp h b hb
  | node w l r il ir =>
    simp only [probe,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at h
    rcases h with rfl|h
    · simp at live
    simp only [locate,Nat.blt_eq] at loc
    split at loc
    · rename_i lt
      apply il h.1 loc
      change (bits &&& ((1 <<< w)-1)).testBit i = true
      rw [Nat.testBit_and]; simp [Nat.shiftLeft_eq,lt,live]
    · rename_i ge
      apply ir h.2 loc
      change (bits >>> w).testBit (i-w) = true
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (by omega)]
      exact live

theorem col_ok {rev : Bool} {tree : Tree} {ms : List Mask} {b : Nat}
    (h : column rev tree ms b = true) :
    ms.all (containsY (reflect rev b / 16)) = true ∧
    locate b tree ((reflect rev b / 16)%j) = true := by
  unfold column at h
  have eq : Nat.shiftRight (reflect rev b) 4 = reflect rev b / 16 := by
    change (reflect rev b >>> 4) = _;rw [Nat.shiftRight_eq_div_pow]
  rw [eq] at h
  obtain ⟨c,d⟩ := (Bool.and_eq_true ..).mp h
  refine ⟨List.all_eq_true.mpr ?_,d⟩
  intro z hz
  have hz' := List.all_eq_true.mp c z hz
  unfold maskTest at hz'
  rw [fetch_correct] at hz'
  exact hz'

def Certified (ms : List Mask) : Prop :=
  ms.all (valid j) = true ∧ ∀ d, goodE d = true → ms.all (containsE d) = true

theorem inspect {rev : Bool} {tree : Tree} {ms : List Mask} {a b e : Nat}
    (cert : Certified ms) (run : row rev tree ms a = true) (fit : column rev tree ms b = true)
    (eq : reflect rev b = reflect rev a + e) (dv : 16 ∣ e) (good : goodE (e/16) = true) :
    (if rev then filterPair b a else filterPair a b) = true := by
  obtain ⟨cy,pos⟩ := col_ok fit
  exact probe_ok run pos (sig_live (by decide : 0<j) cert.1 eq dv cy (cert.2 _ good))

theorem no_pair {s x y : Nat} (hit : Strip.Hit s x y) (pair : filterPair x y = true) : False := by
  obtain ⟨d,lt,full,_,hd,eq,co,_,_⟩ := hit
  have pass := Strip.possible_ok (by omega : 0<16*d) lt full
  have hdif : Nat.sub y x = 16*d := by change y-x=16*d; omega
  have div : Nat.mod (16*d) 16 = 0 := by change (16*d)%16=0;omega
  rw [filterPair,Nat.blt_eq.mpr (by omega : x<y),hdif,div,Nat.beq_eq.mpr co.gcd_eq_one,
      Batch.same,pass] at pair
  contradiction

#print axioms no_pair
#print axioms inspect
end Erdos939.Folded
