import ab.Diff780
import ab.Crt780
import Even74

namespace Erdos939.Diff
open Erdos939.Cover
set_option maxHeartbeats 1600000

def familySafe (s : Nat) (r : Mask) : Prop :=
  ∀ p ∈ evenFamilies s, ∀ k : Nat, 0 < k → k^4 ≤ p.2 → containsE (p.1*k^4) r = true

theorem crt_safe {s : Nat} {r : Mask} {qs : List Nat} {cut : Nat}
    (pos : 0 < qs.prod) (he : r.width = qs.prod)
    (check : (evenFamilies s).all (family qs.prod r.values cut (roots qs)) = true) :
    familySafe s r := by
  intro p hp k hk hcap
  unfold containsE
  rw [he]
  exact family_cover pos check ⟨p,hp,k,hk,hcap,rfl⟩

def supported (s : Nat) (rs : List Mask) := ∀ r ∈ rs, familySafe s r

theorem supported_at {s : Nat} {rs : List Mask} {p : Nat × Nat} {k : Nat}
    (ok : supported s rs) (hp : p ∈ evenFamilies s) (hk : 0 < k) (hcap : k^4 ≤ p.2) :
    rs.all (containsE (p.1*k^4)) = true :=
  List.all_eq_true.mpr fun r hr => ok r hr p hp k hk hcap

/-- Optional reflection makes the smaller bucket the row side. -/
def point (rev : Bool) (n : Nat) := if rev then 2^74 - n else n

def rowInput (rev : Bool) (x y : Nat) := if rev then y else x

def order (s x y : Nat) : Bool :=
  if s == 0 then decide (y-x < x) else decide (x < y-x)

def test (s : Nat) (extra : List Mask) (x y : Nat) : Bool :=
  !(x < y && order s x y && extra.all (containsE ((y-x)/16)) && x.gcd y == 1)

inductive Tree
  | leaf (ys : List Nat)
  | node (h : Nat) (l r : Tree)

def find (y : Nat) : Tree → Nat → Bool
  | .leaf ys, _ => ys.contains y
  | .node h l r, i => if i<h then find y l i else find y r (i-h)

def probe (s : Nat) (rev : Bool) (extra : List Mask) (x : Nat) : Tree → Nat → Bool
  | .leaf ys, bits => bits == 0 || ys.all fun y =>
      test s extra (rowInput rev x y) (rowInput rev y x)
  | .node h l r, bits => bits == 0 ||
      (probe s rev extra x l (bits % (1 <<< h)) && probe s rev extra x r (bits >>> h))

theorem probe_test {s x y i bits : Nat} {rev : Bool} {extra : List Mask} {t : Tree}
    (safe : probe s rev extra x t bits = true)
    (here : find y t i = true) (live : bits.testBit i = true) :
    test s extra (rowInput rev x y) (rowInput rev y x) = true := by
  induction t generalizing i bits with
  | leaf ys =>
    rw [probe,Bool.or_eq_true] at safe
    rcases safe with e|h
    · simp [beq_iff_eq.mp e] at live
    · exact List.all_eq_true.mp h _ (List.contains_iff_mem.mp here)
  | node h l r hl hr =>
    rw [probe,Bool.or_eq_true,Bool.and_eq_true] at safe
    rcases safe with e|⟨left,right⟩
    · simp [beq_iff_eq.mp e] at live
    rw [find] at here
    split at here
    · rename_i hi
      exact hl left here (by simp [Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,hi,live])
    · rename_i hi
      exact hr right here (by rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)];exact live)

structure Job where
  rev : Bool
  j : Nat
  masks : List Mask
  extra : List Mask
  tree : Tree

def column (t : Job) (y : Nat) : Bool :=
  let v := point t.rev y / 16
  t.masks.all (containsY v) && find y t.tree (v%t.j)

def run (s : Nat) (t : Job) (x : Nat) : Bool :=
  (!t.rev || decide (x ≤ 2^74)) &&
    probe s t.rev t.extra x t.tree (sig t.j (point t.rev x) t.masks)

structure Works (s : Nat) (t : Job) (xs ys : List Nat) : Prop where
  pos : 0 < t.j
  validMasks : t.masks.all (valid t.j) = true
  supportMain : supported s t.masks
  supportExtra : supported s t.extra
  columns : ∀ y ∈ (if t.rev then xs else ys), column t y = true
  rows : ∀ x ∈ (if t.rev then ys else xs), run s t x = true

theorem works_sound {s x y : Nat} {xs ys : List Nat} {t : Job} {p : Nat × Nat} {k : Nat}
    (h : Works s t xs ys) (hs : s ≤ 1) (hx : x ∈ xs) (hy : y ∈ ys)
    (hp : p ∈ evenFamilies s) (hk : 0 < k) (hcap : k^4 ≤ p.2)
    (hd : 0 < p.1*k^4) (eq : y=x+16*(p.1*k^4)) (co : x.Coprime y)
    (small : s=0 → 16*(p.1*k^4)<x) (large : s=1 → x<16*(p.1*k^4)) : False := by
  let a := rowInput t.rev x y
  let b := rowInput t.rev y x
  have ha : a ∈ (if t.rev then ys else xs) := by unfold a rowInput; split <;> assumption
  have hb : b ∈ (if t.rev then xs else ys) := by unfold b rowInput; split <;> assumption
  obtain ⟨cc,loc⟩ := (Bool.and_eq_true ..).mp (h.columns _ hb)
  obtain ⟨cap,pr⟩ := (Bool.and_eq_true ..).mp (h.rows _ ha)
  have pe : point t.rev b = point t.rev a + 16*(p.1*k^4) := by
    unfold a b at *
    cases rev : t.rev <;> simp [rowInput,point,rev] at cap ⊢ <;> omega
  have ec := supported_at h.supportMain hp hk hcap
  have ce : t.masks.all (containsE ((16*(p.1*k^4))/16)) = true := by simpa using ec
  have live := sig_live h.pos h.validMasks pe (dvd_mul_right 16 _) cc ce
  have z := probe_test pr loc live
  have zz : test s t.extra x y = true := by
    unfold a b at z
    cases rev : t.rev <;> simpa [rowInput,rev] using z
  have e : (y-x)/16=p.1*k^4 := by omega
  have ord : order s x y = true := by
    unfold order
    split
    · rename_i h0
      have := small (beq_iff_eq.mp h0)
      exact decide_eq_true (by omega)
    · rename_i h0
      have := large (by simp at h0;omega)
      exact decide_eq_true (by omega)
  have ext := supported_at h.supportExtra hp hk hcap
  simp [test,show x<y by omega,ord,e,ext,co.gcd_eq_one] at zz

#print axioms works_sound
end Erdos939.Diff
