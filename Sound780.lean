import Generate780
import Fast780

namespace Erdos939.Fast

theorem diff_bad {t : Tab} {x e : Nat} (he : covers t e = true) (hc : x.Coprime e) :
    diff t (pack x) (pack (x+e)) = true → False := by
  change (maybe t _ && _) = true at he
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp he
  have hu : UInt64.ofNat (x+e) - UInt64.ofNat x = UInt64.ofNat e := by
    rw [Nat.add_comm, UInt64.ofNat_add, UInt64.add_sub_cancel]
  simp only [diff, pack, hu, Nat.add_sub_cancel_left]
  simp [h₁, accept, h₂, (Nat.coprime_self_add_right.mpr hc).gcd_eq_one]

theorem sum_bad {t : Tab} {x y : Nat} (he : covers t (x+y) = true) (hc : x.Coprime y) :
    add t (pack x) (pack y) = true → False := by
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp he
  simp [add, pack, ← UInt64.ofNat_add, h₁, accept, h₂, hc.gcd_eq_one]

theorem mem_bucket {x r : Nat} {l : List Nat} (hx : x ∈ l) (hr : x%16 = r) :
    pack x ∈ bucket l r :=
  List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr hr⟩,rfl⟩

set_option maxHeartbeats 1000000 in
theorem sound {l : List Nat} (good : check l = true) {a b : Nat}
    (_hp : 0 < a) (ha : a ∈ l) (hb : b ∈ l) (_hab : a < b) (hc : a.Coprime b) (hs : a+b ∈ l) : False := by
  let t := make (l.filter fun e => e%16 == 0)
  obtain ⟨par,rows⟩ := (Bool.and_eq_true ..).mp good
  have par' {u : Nat} (hu : u ∈ l) : u%2 = 1 ∨ (u%16 = 0 ∧ covers t u = true) := by
    simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using List.all_eq_true.mp par u hu
  have get {x : Nat} (hx : x ∈ l) (o : x%2=1) :=
    (Bool.and_eq_true ..).mp
      (List.all_eq_true.mp (List.all_eq_true.mp rows (x%16) (by simp; omega))
        (pack x) (mem_bucket hx rfl))
  have difference {x e : Nat} (hx : x ∈ l) (hs' : x+e ∈ l)
      (co : x.Coprime e) (ox : x%2=1) (ee : e%16=0 ∧ covers t e = true) : False := by
    exact diff_bad ee.2 co (List.all_eq_true.mp (get hx ox).1 (pack (x+e))
      (mem_bucket hs' (by have := ee.1; omega)))
  rcases par' ha with oa | ea
  · rcases par' hb with ob | eb
    · have es := (par' hs).resolve_left (by omega)
      exact sum_bad es.2 hc (List.all_eq_true.mp (get ha oa).2 (pack b)
        (mem_bucket hb (by have := es.1; omega)))
    · exact difference ha hs hc oa eb
  · rcases par' hb with ob | eb
    · exact difference hb (by rwa [Nat.add_comm]) hc.symm ob ea
    · have ea' := ea.1
      have eb' := eb.1
      have d : 2 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
      rw [hc.gcd_eq_one] at d
      omega

theorem rootsEq (e budget : Nat) : roots780 e budget = Erdos939.roots780 e budget := by
  suffices ∀ fuel i acc, rootsAux780 e budget fuel i acc =
      Erdos939.rootsAux780 e budget fuel i acc from this budget 1 []
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro i acc
    rw [rootsAux780, Erdos939.rootsAux780]
    split
    · exact ih _ _
    · rfl

theorem sqEq (n : Nat) : squarefree780 n = Erdos939.squarefree780 n := by
  suffices ∀ fuel d, squarefreeAux780 n fuel d = Erdos939.squarefreeAux780 n fuel d from this n 2
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro d
    rw [squarefreeAux780, Erdos939.squarefreeAux780]
    split_ifs <;> first | rfl | exact ih _

theorem listEq (N : Nat) : enumerate4 N = Erdos939.enumerate4 N := by
  simp only [enumerate4, Erdos939.enumerate4, enumerate4With, Erdos939.enumerate4With,
    coefficients780, Erdos939.coefficients780, rootsEq, sqEq]

theorem exclude {k : Nat} (cert : run k = true) (a b : Nat)
    (ha : 0 < a) (hab : a < b) (hc : Nat.Coprime a b)
    (fa : Nat.Full 4 a) (fb : Nat.Full 4 b) (fs : Nat.Full 4 (a+b)) (lt : a+b < 2^k) : False := by
  unfold run at cert
  rw [listEq] at cert
  exact sound cert ha (mem_enumerate4 (bound := 2^k) ha (by omega) fa)
    (mem_enumerate4 (bound := 2^k) (ha.trans hab) (by omega) fb) hab hc
    (mem_enumerate4 (bound := 2^k) (by omega) lt fs)

#print axioms exclude
end Erdos939.Fast
