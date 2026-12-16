namespace Erdos939.Batch
def P : Nat := 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210
def test (n m bits : Nat) := Nat.testBit bits (n % m)
def walk (j n : Nat) : Nat → Nat → Nat → Bool
  | 0, lo, _ => Nat.beq (lo^j) n
  | t+1, lo, hi =>
    let mid := (lo+hi)/2
    if Nat.ble (mid^j) n then walk j n t mid hi else walk j n t lo mid

def bits4_1040 : Nat := 0x10000000200000000000000010000000000000000000000000000000000000000000200000000000000010002000000000000000100000000000000000002000000000000000100000000000000000000000200000000000000010000000000000000000000000000000000000000000200020000000000010003
def bits4_493 : Nat := 0x20100001c800400240000800000042000000108000080440004200010018000800000001800000046000100111008000080000200000010000040010003
def hit4 (n : Nat) : Bool :=
  test n 1040 bits4_1040 &&
  test n 493 bits4_493 &&
  walk 4 n 19 0 524288
def bits5_341 : Nat := 0x1000000020000020040000600c0000000000000c0000000c0000000000000c018000080100000100000003
def bits5_41 : Nat := 0x1410800420b
def bits5_61 : Nat := 0x1005810120206803
def hit5 (n : Nat) : Bool :=
  test n 341 bits5_341 &&
  test n 41 bits5_41 &&
  test n 61 bits5_61 &&
  walk 5 n 19 0 524288
def bits6_504 : Nat := 0x200000000000000000000000000000000000001010000000000000202000000000000000000000000000000000000010000000000000003
def bits6_247 : Nat := 0x8001002000000400000000100000000000000002001000000c004000003
def hit6 (n : Nat) : Bool :=
  test n 504 bits6_504 &&
  test n 247 bits6_247 &&
  walk 6 n 19 0 524288
def bits7_1247 : Nat := 0x40000000000000000000030000000000800000000004000000000100000000000000000000021000000000000000000000200000010008000000000000000002003000000080000000000000c0000003000000000000010000000c004000000000000000001000800000040000000000000000000008400000000000000000000080000000002000000000010000000000c000000000000000000003
def bits7_71 : Nat := 0x440240400002024023
def bits7_113 : Nat := 0x10004800042a20001150800048003
def hit7 (n : Nat) : Bool :=
  test n 1247 bits7_1247 &&
  test n 71 bits7_71 &&
  test n 113 bits7_113 &&
  walk 7 n 19 0 524288
def hits (u : Nat) : Bool := hit4 u || hit5 u || hit6 u || hit7 u

def possible (n : Nat) : Bool :=
  let g := Nat.gcd n P
  Nat.beq (Nat.mod n (g^4)) 0 && hits (n / Nat.gcd n (g^74))

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1,v => Nat.mod v 18889465931478580854784 :: unpack k (Nat.shiftRight v 74)

def less (m x : Nat) := Nat.blt x m
structure Block where
  lo : Nat
  hi : Nat
  m : Nat
  g : Nat
  xs : List Nat
  ys : List (List Nat)

def inside (q : Block) (y : Nat) :=
  Nat.ble q.lo y && Nat.blt y q.hi && Nat.beq (Nat.gcd y q.m) q.g

def eligible (s : Nat) (q : Block) (x : Nat) :=
  (if Nat.beq s 0 then Nat.blt x q.hi && Nat.blt q.lo (x+x)
   else Nat.blt (x+x) q.hi) && Nat.beq (Nat.gcd x q.g) 1

def covers (m : Nat) (ys : List Nat) (qs : List Block) :=
  ys.all fun y => less m y && qs.any fun q => inside q y

def aligns (s : Nat) (xs ys : List Nat) (q : Block) :=
  (xs.filter (eligible s q) == q.xs) && (ys.filter (inside q) == q.ys.flatten)

def pair0 (x y : Nat) :=
  !(Nat.blt x y && Nat.blt y (x+x) &&
    Nat.beq (Nat.gcd x y) 1 && possible (Nat.sub y x))

def pair1 (x y : Nat) :=
  !(Nat.blt (x+x) y && Nat.beq (Nat.gcd x y) 1 && possible (Nat.sub y x))

def check (s : Nat) (xs ys : List Nat) :=
  if Nat.beq s 0 then ys.all fun y => xs.all fun x => pair0 x y
  else ys.all fun y => xs.all fun x => pair1 x y

def Ready (s : Nat) (xs ys : List Nat) (q : Block) :=
  aligns s xs ys q = true ∧ ∀ l ∈ q.ys, check s q.xs l = true

end Erdos939.Batch
