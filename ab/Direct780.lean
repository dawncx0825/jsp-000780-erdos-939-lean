import ab.FastCheck780
import ab.Empty780
import Direct74

namespace Erdos939.Strip
open Erdos939.Cover

set_option maxHeartbeats 800000

/-- A primitive even difference is the only kind of hit that matters. -/
def Hit (s x y : Nat) : Prop :=
  ∃ d : Nat, 16*d < 2^74 ∧ Nat.Full 4 (16*d) ∧ 0<x ∧ 0<d ∧
    y=x+16*d ∧ x.Coprime y ∧ (s=0 → 16*d<x) ∧ (s=1 → x<16*d)

def Clear (s : Nat) (xs ys : List Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ¬ Hit s x y

def pair (s x y : Nat) : Bool :=
  !(Nat.blt x y && (if Nat.beq s 0 then Nat.blt (Nat.sub y x) x else Nat.blt x (Nat.sub y x))
    && Nat.beq (Nat.gcd x y) 1 && possible (Nat.sub y x))

theorem pair_sound {s x y : Nat} (hs : s≤1) (hit : Hit s x y) :
    pair s x y = false := by
  obtain ⟨d,h,f,_,hd,eq,co,small,large⟩ := hit
  have ht := possible_ok (by omega) h f
  have hv : y-x=16*d := by omega
  have hz : Nat.blt x y = true := Nat.blt_eq.mpr (by omega)
  have heq : Nat.sub y x = 16*d := hv
  unfold pair
  rw [hz,heq,Nat.beq_eq.mpr co.gcd_eq_one,ht]
  by_cases e : s=0
  · rw [ite_eq_left (Nat.beq_eq.mpr e),Nat.blt_eq.mpr (small e)]
    rfl
  · rw [ite_eq_right (fun a => e (Nat.beq_eq.mp a)),Nat.blt_eq.mpr (large (by omega))]
    rfl

theorem by_all {s : Nat} {xs ys : List Nat} (hs : s≤1)
    (ok : (ys.all fun y => xs.all fun x => pair s x y) = true) :
    Clear s xs ys := by
  intro x hx y hy hit
  have a := List.all_eq_true.mp (List.all_eq_true.mp ok y hy) x hx
  rw [pair_sound hs hit] at a
  contradiction

/-- A patch contains odd sums in [lo,hi) divisible by g.
No claim that the patches are disjoint is needed. -/
structure Patch where
  lo : Nat
  hi : Nat
  g : Nat

def active (b : Patch) (y : Nat) :=
  Nat.ble b.lo y && Nat.blt y b.hi && Nat.beq (Nat.mod y b.g) 0

def candidate (s : Nat) (b : Patch) (x : Nat) :=
  (if Nat.beq s 0 then (Nat.blt b.lo (2*x) && Nat.blt x b.hi)
   else Nat.blt (2*x) b.hi) && Nat.beq (Nat.gcd x b.g) 1

theorem candidate_ok {s x y : Nat} {b : Patch} (hs : s≤1)
    (hit : Hit s x y) (ay : active b y = true) : candidate s b x = true := by
  obtain ⟨d,_,_,_,hd,eq,co,small,large⟩ := hit
  simp only [active,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ay
  obtain ⟨⟨lo,hi⟩,mod0⟩ := ay
  have gd : b.g ∣ y := Nat.dvd_of_mod_eq_zero mod0
  have hgd : Nat.gcd x b.g = 1 :=
    Nat.eq_one_of_dvd_coprimes co (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans gd)
  simp only [candidate,Bool.and_eq_true,Nat.beq_eq,hgd,and_true]
  split
  · simp only [Bool.and_eq_true,Nat.blt_eq]
    omega
  · rw [Nat.blt_eq]
    omega

theorem by_patches {s : Nat} {xs ys : List Nat} {bs : List Patch} (hs : s≤1)
    (cover : (ys.all fun y => bs.any fun b => active b y) = true)
    (sub : ∀ b ∈ bs, Clear s (xs.filter (candidate s b)) (ys.filter (active b))) :
    Clear s xs ys := by
  intro x hx y hy hit
  obtain ⟨b,hb,a⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover y hy)
  exact sub b hb x (List.mem_filter.mpr ⟨hx,candidate_ok hs hit a⟩) y
    (List.mem_filter.mpr ⟨hy,a⟩) hit

theorem by_chunks {s : Nat} {xs ys : List (List Nat)}
    (sub : ∀ a ∈ xs, ∀ b ∈ ys, Clear s a b) : Clear s xs.flatten ys.flatten := by
  intro x hx y hy
  obtain ⟨a,ha,hax⟩ := List.mem_flatten.mp hx
  obtain ⟨b,hb,hby⟩ := List.mem_flatten.mp hy
  exact sub a ha b hb x hax y hby

theorem direct_of_clear
    (jobs : ∀ s : Nat, s ≤ 1 → ∀ r : Nat, r<16 → r%2=1 →
      ∀ t u : Nat, t ≤ 2 → u ≤ 2 → t=2 ∨ u=2 →
      Diff.possible r t → Diff.possible r u →
      Clear s (values (1-s) r t) (values 2 r u)) :
    Direct := by
  intro s hs r hr odd t u ht hu tags x hx y hy d h f hp hd eq co small large
  exact jobs s hs r hr odd t u ht hu tags (Diff.possible_of_member odd hx)
    (Diff.possible_of_member odd hy) x hx y hy ⟨d,h,f,hp,hd,eq,co,small,large⟩

#print axioms by_all
#print axioms by_patches
#print axioms direct_of_clear
end Erdos939.Strip
