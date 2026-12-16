import Lean
open Lean Elab Term
namespace Large
/-- Construct a single kernel numeral from a hexadecimal string.
Correctness of proof terms does not rely on implementation of this parser. -/
private def nibble (c : Char) : Nat :=
  if 'a' ≤ c then c.toNat - 'a'.toNat + 10 else c.toNat - '0'.toNat

private def raw (s : String) : Nat :=
  let pieces := s.toList.toArray
  let rec parse (start n : Nat) : Nat :=
    if n ≤ 8 then
      (pieces.extract start (start+n)).foldl (fun a c => a*16+nibble c) 0
    else
      let k := n / 2
      (parse start (n-k) <<< (4*k)) ||| parse (start+n-k) k
  termination_by n
  decreasing_by all_goals omega
  parse 0 pieces.size
elab "hex780 " s:str : term => do
  let v := s.getString
  unless v.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do throwError "invalid digit"
  pure (mkRawNatLit (raw v))
end Large
