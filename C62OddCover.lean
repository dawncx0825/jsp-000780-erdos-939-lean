import C62Ex1
import C62Ex3
import C62Ex5
import C62Ex7
import C62Ex9
import C62Ex11
import C62Ex13
import C62Ex15
namespace Erdos939.C62
set_option maxRecDepth 130000
set_option maxHeartbeats 1000000000
theorem odds_cover {a : Nat} (o : a%2=1) (bound : a < 2^62) (f : Nat.Full 4 a) :
    a ∈ odds (a%16) := by
  have h := odd_shape o bound f
  by_cases e1 : a%16=1
  · rw [e1,beq_iff_eq.mp co1,beq_iff_eq.mp ex1] at h
    rw [e1]
    exact h
  by_cases e3 : a%16=3
  · rw [e3,beq_iff_eq.mp co3,beq_iff_eq.mp ex3] at h
    rw [e3]
    exact h
  by_cases e5 : a%16=5
  · rw [e5,beq_iff_eq.mp co5,beq_iff_eq.mp ex5] at h
    rw [e5]
    exact h
  by_cases e7 : a%16=7
  · rw [e7,beq_iff_eq.mp co7,beq_iff_eq.mp ex7] at h
    rw [e7]
    exact h
  by_cases e9 : a%16=9
  · rw [e9,beq_iff_eq.mp co9,beq_iff_eq.mp ex9] at h
    rw [e9]
    exact h
  by_cases e11 : a%16=11
  · rw [e11,beq_iff_eq.mp co11,beq_iff_eq.mp ex11] at h
    rw [e11]
    exact h
  by_cases e13 : a%16=13
  · rw [e13,beq_iff_eq.mp co13,beq_iff_eq.mp ex13] at h
    rw [e13]
    exact h
  by_cases e15 : a%16=15
  · rw [e15,beq_iff_eq.mp co15,beq_iff_eq.mp ex15] at h
    rw [e15]
    exact h
  omega
#print axioms odds_cover
end Erdos939.C62
