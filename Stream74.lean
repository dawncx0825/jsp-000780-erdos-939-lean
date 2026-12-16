import Push74
import Unpack74
namespace Erdos939.Cover.Stream74
open Erdos939.C62

abbrev Pair := Nat × Nat
abbrev Cursor := Nat × Nat × Nat × Nat
abbrev State := Option Cursor × List Pair

def decode : Nat → Nat → List Pair
  | 0, _ => []
  | n+1, bits =>
    (Nat.mod bits 18889465931478580854784,
      Nat.mod (Nat.shiftRight bits 74) 18889465931478580854784) ::
    decode n (Nat.shiftRight bits 148)

def init (a : Pair) : Cursor := (a.1,a.2,a.2,1)
def tailValues (p : Cursor) :=
  (upto 4 p.2.1 p.2.2.1 p.2.2.2).map (fun x => x^4*p.1)
def residual : Option Cursor → List Nat
  | none => []
  | some p => tailValues p
def live : Cursor → Bool
  | (_,_,0,_) => false
  | (_,k,_+1,x) => Nat.ble (x^4) k
def trim (p : Cursor) : Option Cursor := if live p then some p else none

theorem trim_ok (p : Cursor) : residual (trim p) = tailValues p := by
  rcases p with ⟨c,k,f,x⟩
  cases f with
  | zero => simp [trim,live,residual,tailValues,upto]
  | succ f =>
    by_cases h : Nat.ble (x^4) k = true
    · simp [trim,live,h,residual]
    · simp [trim,live,h,residual,tailValues,upto]

def read : Cursor → Option (Nat × Option Cursor)
  | (_,_,0,_) => none
  | (c,k,f+1,x) =>
    if Nat.ble (x^4) k then some (x^4*c,trim (c,k,f,x+2)) else none

theorem read_ok {p : Cursor} {z : Nat × Option Cursor} (h : read p = some z) :
    tailValues p = z.1 :: residual z.2 := by
  rcases p with ⟨c,k,f,x⟩
  cases f with
  | zero => contradiction
  | succ f =>
    by_cases b : Nat.ble (x^4) k = true
    · simp only [read,b,ite_true,Option.some.injEq] at h
      subst z
      simp [tailValues,upto,b,trim_ok]
    · simp [read,b] at h

def content (u : State) := residual u.1 ++ u.2.flatMap expandRow
def load : State → Option (Cursor × List Pair)
  | (some p,cs) => some (p,cs)
  | (none,c::cs) => some (init c,cs)
  | (none,[]) => none

theorem load_ok {u : State} {z : Cursor × List Pair} (h : load u = some z) :
    content u = tailValues z.1 ++ z.2.flatMap expandRow := by
  rcases u with ⟨_|p,cs⟩
  · cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [load,Option.some.injEq] at h
      subst z
      rw [content,residual,List.nil_append,List.flatMap_cons]
      rfl
  · simp only [load,Option.some.injEq] at h
    subst z
    rfl

def run (v : Option Cursor) : List Nat → State → Bool
  | [], u => u == (v,[])
  | y::ys, u =>
    match load u with
    | none => false
    | some z =>
      match read z.1 with
      | none => false
      | some a => Nat.beq y a.1 && run v ys (a.2,z.2)

theorem run_ok {v : Option Cursor} {ys : List Nat} {u : State}
    (h : run v ys u = true) : content u = ys ++ residual v := by
  induction ys generalizing u with
  | nil =>
    rw [run,beq_iff_eq] at h
    subst u
    simp [content]
  | cons y ys ih =>
    cases hl : load u with
    | none => simp [run,hl] at h
    | some z =>
      cases hr : read z.1 with
      | none => simp [run,hl,hr] at h
      | some a =>
        simp only [run,hl,hr,Bool.and_eq_true,Nat.beq_eq] at h
        rw [load_ok hl,read_ok hr,List.cons_append,h.1,List.cons_append]
        exact congrArg (List.cons a.1) (ih h.2)

inductive Chain : Option Cursor → List (List Pair) → List (List Nat) → Prop
  | stop : Chain none [] []
  | link {u v cs ys css yss} (h : run v ys (u,cs) = true)
      (tail : Chain v css yss) : Chain u (cs::css) (ys::yss)

theorem chain_ok {u css yss} (h : Chain u css yss) :
    residual u ++ css.flatten.flatMap expandRow = yss.flatten := by
  induction h with
  | stop => rfl
  | link h _ ih =>
    have H := run_ok h
    simp only [content] at H
    rw [List.flatten_cons,List.flatMap_append,← List.append_assoc,H,List.append_assoc,ih,
      List.flatten_cons]

theorem assemble {s r t : Nat} {css yss} (a : subset s r t = css.flatten)
    (h : Chain none css yss) : values s r t = yss.flatten := by
  rw [values_eq,rows,a]
  exact chain_ok h

#print axioms assemble
end Erdos939.Cover.Stream74
