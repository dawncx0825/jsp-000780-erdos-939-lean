import ab.ABBounds780
namespace Erdos939.Diff
open Erdos939.Cover
set_option maxHeartbeats 700000

def possible (r t : Nat) := t = 2 ∨ r = 1 ∨ (r = 9 ∧ t = 1)

private theorem sixth {z : Nat} (o : z^6 % 16 % 2 = 1) :
    z^6 % 16 = 1 ∨ z^6 % 16 = 9 := by
  have h : ∀ i : Fin 16, i.val^6%16%2 = 1 → i.val^6%16=1 ∨ i.val^6%16=9 := by decide
  rw [Nat.pow_mod] at o ⊢
  exact h ⟨z%16, Nat.mod_lt _ (by decide)⟩ o

theorem possible_of_member {n s r t : Nat} (ho : r%2=1) (h : n ∈ values s r t) :
    possible r t := by
  rw [values_eq] at h
  obtain ⟨_, hp, _⟩ := List.mem_flatMap.mp h
  obtain ⟨p, hp, _⟩ := List.mem_map.mp hp
  obtain ⟨hf, hpass⟩ := List.mem_filter.mp hp
  obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hf
  obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp hw
  obtain ⟨y, _, he⟩ := List.mem_map.mp hz
  subst p
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpass
  obtain ⟨⟨ht, hr⟩,_⟩ := hpass
  by_cases hs : y=1 ∧ w=1
  · simp [tagOf,hs.1,hs.2] at ht hr
    change z^6 % 16 = r at hr
    by_cases hz1 : z=1
    · right;left;simpa [hz1] using hr.symm
    simp [hz1] at ht
    rw [← hr] at ho
    unfold possible
    rcases sixth ho with a|a
    · exact .inr (.inl (hr.symm.trans a))
    · exact .inr (.inr ⟨hr.symm.trans a, ht.symm⟩)
  · simp [tagOf,hs] at ht
    exact .inl ht.symm

theorem from_real_jobs
    (jobs : ∀ s : Nat, s ≤ 1 → ∀ r : Nat, r<16 → r%2=1 →
      ∀ t u : Nat, t ≤ 2 → u ≤ 2 → t=2 ∨ u=2 →
      possible r t → possible r u →
      ∃ job, Works s job (values (1-s) r t) (values 2 r u)) :
    Remaining := by
  intro s hs r hr odd t u ht hu tags x hx y hy p hp k hk hcap
  dsimp only
  intro _ hd eq co small large
  obtain ⟨job,ok⟩ := jobs s hs r hr odd t u ht hu tags
    (possible_of_member odd hx) (possible_of_member odd hy)
  exact works_sound ok hs hx hy hp hk hcap hd eq co small large

#print axioms from_real_jobs
end Erdos939.Diff
