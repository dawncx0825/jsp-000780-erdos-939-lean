import C62Odds
import C62Z1
import C62Z3
import C62Z9
import C62Z11
import C62Proof

namespace Erdos939.C62
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

theorem join_pairs
    (h1 : run z1 O15 = true) (t1 : O1.all (validZ z1) = true)
    (h3 : run z3 O13 = true) (t3 : O3.all (validZ z3) = true)
    (h9 : run z9 O7 = true) (t9 : O9.all (validZ z9) = true)
    (h11 : run z11 O5 = true) (t11 : O11.all (validZ z11) = true)
    {a b : Nat} (ha : a ∈ odds (a%16)) (hb : b ∈ odds (b%16))
    (oa : a%2 = 1) (ob : b%2 = 1) (hc : Nat.Coprime a b)
    (he : 16 ∣ a+b) (h : validC (a+b) = true ∧ extraC (a+b) = true) : False := by
  have he' : 16 ∣ b+a := by rwa [Nat.add_comm]
  have h' : validC (b+a) = true ∧ extraC (b+a) = true := by rwa [Nat.add_comm]
  have alternatives : (a%16=15 ∧ b%16=1) ∨ (b%16=15 ∧ a%16=1) ∨
      (a%16=13 ∧ b%16=3) ∨ (b%16=13 ∧ a%16=3) ∨
      (a%16=7 ∧ b%16=9) ∨ (b%16=7 ∧ a%16=9) ∨
      (a%16=5 ∧ b%16=11) ∨ (b%16=5 ∧ a%16=11) := by omega
  rcases alternatives with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · rw [x] at ha
    rw [y] at hb
    exact apply_pair h1 t1 ha hb oa hc he h
  · rw [x] at hb
    rw [y] at ha
    exact apply_pair h1 t1 hb ha ob hc.symm he' h'
  · rw [x] at ha
    rw [y] at hb
    exact apply_pair h3 t3 ha hb oa hc he h
  · rw [x] at hb
    rw [y] at ha
    exact apply_pair h3 t3 hb ha ob hc.symm he' h'
  · rw [x] at ha
    rw [y] at hb
    exact apply_pair h9 t9 ha hb oa hc he h
  · rw [x] at hb
    rw [y] at ha
    exact apply_pair h9 t9 hb ha ob hc.symm he' h'
  · rw [x] at ha
    rw [y] at hb
    exact apply_pair h11 t11 ha hb oa hc he h
  · rw [x] at hb
    rw [y] at ha
    exact apply_pair h11 t11 hb ha ob hc.symm he' h'

#print axioms join_pairs
end Erdos939.C62
