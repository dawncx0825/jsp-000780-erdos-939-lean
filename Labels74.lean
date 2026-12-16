import ab.Direct780
namespace Erdos939.Cover
open Erdos939

/-- Odd residue, odd summand type, sum type. Each row occurs for either even slot. -/
def labels : List (Nat × Nat × Nat) :=
  [(1,0,2),(1,1,2),(1,2,0),(1,2,1),(1,2,2),
   (3,2,2),(5,2,2),(7,2,2),(9,1,2),(9,2,1),(9,2,2),(11,2,2),(13,2,2),(15,2,2)]

theorem label_count : labels.length * 2 = 28 ∧ labels.Nodup := by decide +kernel

theorem labels_complete {r t u : Nat} (hr : r<16) (ho : r%2=1)
    (ht : t≤2) (hu : u≤2) (hs : t=2 ∨ u=2)
    (pt : Diff.possible r t) (pu : Diff.possible r u) : (r,t,u) ∈ labels := by
  have verify : ∀ a : Fin 16, ∀ b c : Fin 3, a.val%2=1 →
      b.val=2 ∨ c.val=2 →
      (b.val=2 ∨ a.val=1 ∨ (a.val=9 ∧ b.val=1)) →
      (c.val=2 ∨ a.val=1 ∨ (a.val=9 ∧ c.val=1)) →
      (a.val,b.val,c.val) ∈ labels := by decide +kernel
  exact verify ⟨r,hr⟩ ⟨t,by omega⟩ ⟨u,by omega⟩ ho hs pt pu

def Pending (s : Nat) (j : Nat × Nat × Nat) : Prop :=
  Strip.Clear s (values (1-s) j.1 j.2.1) (values 2 j.1 j.2.2)

theorem of_labels (done : ∀ j ∈ labels, Pending 0 j ∧ Pending 1 j) : Direct := by
  apply Strip.direct_of_clear
  intro s hs r hr ho t u ht hu tags pt pu
  have pair := done _ (labels_complete hr ho ht hu tags pt pu)
  rcases (by omega : s=0 ∨ s=1) with h|h
  · subst s;exact pair.1
  · subst s;exact pair.2

#print axioms label_count
#print axioms labels_complete
#print axioms of_labels
end Erdos939.Cover
