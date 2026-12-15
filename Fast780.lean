import Std.Data.HashSet

/-! Fast secondary checker. A Boolean test of filter coverage protects against
bad sieve tables. Any actual hit must be non-coprime or it fails the check.
The soundness proof itself uses only kernel axioms. Running the Boolean test
with native_decide adds a separate compiler trust dependency. -/
namespace Erdos939.Fast

def rootsAux780 (e budget : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    if i^e ≤ budget then rootsAux780 e budget fuel (i+1) (i::acc) else acc

def roots780 (e budget : Nat) : List Nat := rootsAux780 e budget budget 1 []

def squarefreeAux780 (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, d =>
    if n < d*d then true
    else if n % (d*d) = 0 then false else squarefreeAux780 n fuel (d+1)

def squarefree780 (n : Nat) : Bool := squarefreeAux780 n n 2

def coefficients780 (budget : Nat) : List Nat :=
  (roots780 7 budget).flatMap fun w =>
  (roots780 6 (budget / w^7)).flatMap fun z =>
  ((roots780 5 (budget / (z^6*w^7))).filter fun y => squarefree780 (y*z*w)).map
    fun y => y^5 * (z^6 * w^7)

/-- Both arguments are exclusive bounds, for n and its coefficient respectively. -/
def enumerate4With (bound cap : Nat) : List Nat :=
  (coefficients780 (min (bound-1) (cap-1))).flatMap fun c =>
    (roots780 4 ((bound-1) / c)).map fun x => x^4*c

def enumerate4 (bound : Nat) : List Nat := enumerate4With bound bound

structure Tab where
  one : ByteArray
  two : ByteArray
  three : ByteArray
  dict : Std.HashSet Nat

@[inline] def pos (w : UInt64) : Nat := (w >>> 41).toNat
@[inline] def bit (w : UInt64) : UInt8 := (1 : UInt8) <<< ((w >>> 38).toUInt8 &&& 7)
@[inline] def seen (b : ByteArray) (w : UInt64) : Bool :=
  b.get! (pos w) &&& bit w != 0
@[inline] def mark (b : ByteArray) (w : UInt64) : ByteArray :=
  b.set! (pos w) (b.get! (pos w) ||| bit w)

def make (ev : List Nat) : Tab :=
  let bits := fun (s : UInt64) =>
    ev.foldl (fun a e => mark a (UInt64.ofNat e * s))
      (ByteArray.mk (Array.replicate (2^23) 0))
  ⟨bits 11400714819323198485, bits 13787848793156543929,
    bits 10723151780598845931, Std.HashSet.ofList ev⟩

@[inline] def maybe (t : Tab) (w : UInt64) : Bool :=
  seen t.one (w * 11400714819323198485) &&
  seen t.two (w * 13787848793156543929) &&
  seen t.three (w * 10723151780598845931)

def covers (t : Tab) (e : Nat) := maybe t (UInt64.ofNat e) && t.dict.contains e

structure Item where
  n : Nat
  lo : UInt64

def pack (x : Nat) : Item := ⟨x, UInt64.ofNat x⟩
def bucket (l : List Nat) (r : Nat) :=
  (l.filter fun x => x%16 == r).map pack

@[noinline] def accept (t : Tab) (x y e : Nat) : Bool :=
  !(t.dict.contains e && x.gcd y == 1)

@[inline] def diff (t : Tab) (x y : Item) : Bool :=
  !maybe t (y.lo - x.lo) || accept t x.n y.n (y.n-x.n)
@[inline] def add (t : Tab) (x y : Item) : Bool :=
  !maybe t (x.lo + y.lo) || accept t x.n y.n (x.n+y.n)

def row (l : List Nat) (t : Tab) (r : Nat) : Bool :=
  let pos := bucket l r
  let neg := bucket l (16-r)
  pos.all fun x => (pos.all fun y => diff t x y) && (neg.all fun y => add t x y)

def check (l : List Nat) : Bool :=
  let t := make (l.filter fun e => e % 16 == 0)
  (l.all fun x => x%2 == 1 || (x%16 == 0 && covers t x)) &&
  ([1,3,5,7,9,11,13,15] : List Nat).all (row l t)

def run (bits : Nat) : Bool := check (enumerate4 (2^bits))
end Erdos939.Fast
