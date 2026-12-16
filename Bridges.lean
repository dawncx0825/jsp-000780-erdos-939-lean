import Pieces
import Sound
import Union74

namespace Erdos939.Folded
open Erdos939.Large0 Erdos939.Diff Erdos939.Cover

def SafeSmall : Prop := ∀ {e : Nat}, 0<e → Nat.Full 4 e → 16 ∣ e → e<2^73 → goodE (e/16) = true
def SafeLarge : Prop := ∀ {x y : Nat}, x ∈ values 0 1 2 → y ∈ values 2 1 0 →
    Strip.Hit 1 x y → 2^73 ≤ y-x → False


theorem revClear {r t u m s : Nat} {tree : Tree} {ms : List Mask}
    (small : SafeSmall) (cert : Certified ms) (hm : m ≤ 2^73)
    (cols : ∀ x ∈ values 0 r t, selected m (column true tree ms) x = true)
    (rows : ∀ y ∈ values 2 r u, bounded m (row true tree ms) y = true) :
    Pending s (r,t,u) := by
  intro x hx y hy hit
  have raw := hit
  obtain ⟨d,_,fe,_,hd,eq,_,_,_⟩ := hit
  have h := rows y hy
  obtain ⟨l,run⟩ := (Bool.and_eq_true ..).mp h
  have ly := Nat.blt_eq.mp l
  have fit := cols x (to_zero hx (by omega))
  rw [selected,Nat.blt_eq.mpr (by omega : x<m)] at fit
  have eq' : reflect true x = reflect true y + 16*d := by
    change 2^74-x=2^74-y+16*d
    omega
  have good := small (by omega : 0<16*d) fe (dvd_mul_right 16 d) (by omega)
  exact no_pair raw (inspect cert run fit eq' (dvd_mul_right 16 d) good)


theorem forwardClear {s : Nat} {tree : Tree} {ms : List Mask}
    (small : SafeSmall) (large : SafeLarge) (cert : Certified ms) (hs : s ≤ 1)
    (cols : ∀ y ∈ values 2 1 0, bounded (2^74) (column false tree ms) y = true)
    (rows : ∀ x ∈ values 0 1 2, row false tree ms x = true)
    (extra : ∀ x ∈ values 1 1 2, high (row false tree ms) x = true) :
    Pending s (1,2,0) := by
  intro x hx y hy hit
  have raw := hit
  obtain ⟨d,_,fe,_,hd,eq,_,lo,_⟩ := hit
  obtain ⟨l,fit⟩ := (Bool.and_eq_true ..).mp (cols y hy)
  have ly := Nat.blt_eq.mp l
  by_cases sz : 2^73 ≤ 16*d
  · have se : s=1 := by omega
    subst s
    exact large hx hy raw (by omega)
  have run : row false tree ms x = true := by
    by_cases v : x<2^73
    · exact rows x (to_zero hx v)
    rcases (show s=0 ∨ s=1 by omega) with z | z
    · subst s
      have fitx := extra x hx
      simpa only [high,Bool.or_eq_true,Nat.blt_eq,show ¬ x<9444732965739290427392 from v,false_or] using fitx
    · subst s
      exact rows x hx
  have good := small (by omega : 0<16*d) fe (dvd_mul_right 16 d) (by omega)
  have eq' : reflect false y = reflect false x + 16*d := eq
  exact no_pair raw (inspect cert run fit eq' (dvd_mul_right 16 d) good)

#print axioms revClear
#print axioms forwardClear
end Erdos939.Folded
