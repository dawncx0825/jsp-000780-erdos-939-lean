import ab.ABCore780
import Combine74
namespace Erdos939.Diff
open Erdos939.Cover
theorem from_jobs
    (jobs : ∀ s : Nat, s ≤ 1 → ∀ r : Nat, r<16 → r%2=1 →
      ∀ t u : Nat, t ≤ 2 → u ≤ 2 → t=2 ∨ u=2 →
      ∃ job, Works s job (values (1-s) r t) (values 2 r u)) :
    Remaining := by
  intro s hs r hr odd t u ht hu tags x hx y hy p hp k hk hcap
  dsimp only
  intro _ hd eq co small large
  obtain ⟨job,ok⟩ := jobs s hs r hr odd t u ht hu tags
  exact works_sound ok hs hx hy hp hk hcap hd eq co small large

#print axioms from_jobs
end Erdos939.Diff
