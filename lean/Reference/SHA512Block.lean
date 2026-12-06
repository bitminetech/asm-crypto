import Reference.SHA512
import EthLib.Base.ByteOrder

namespace Crypto.Reference.SHA512Block

open EthLib.Base.ByteOrder (ofBE toBE)

abbrev Word := BitVec 64
abbrev Block := Vector Word 16

/-- The first eighty primes determine the SHA-512 constants in FIPS 180-4 §4.2.3.
The fixed-point integer cube root supplies the high 64 fractional bits. -/
private def primes : Vector Nat 80 := #v[
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
    31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
    233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
    353, 359, 367, 373, 379, 383, 389, 397, 401, 409
]

private def cubeRootFloor (scaled : Nat) : Nat → Nat → Nat → Nat
  | 0, lower, _ => lower
  | steps + 1, lower, upper =>
    let middle := (lower + upper) / 2
    if middle ^ 3 ≤ scaled then
      cubeRootFloor scaled steps middle upper
    else
      cubeRootFloor scaled steps lower middle

def roundConstant (round : Fin 80) : Word :=
  BitVec.ofNat 64 (cubeRootFloor (primes[round] * 2 ^ 192) 68 0 (2 ^ 68))

def smallSigma0 (x : Word) : Word := x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)
def smallSigma1 (x : Word) : Word := x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)
def bigSigma0 (x : Word) : Word := x.rotateRight 28 ^^^ x.rotateRight 34 ^^^ x.rotateRight 39
def bigSigma1 (x : Word) : Word := x.rotateRight 14 ^^^ x.rotateRight 18 ^^^ x.rotateRight 41

def choose (e f g : Word) := (e &&& f) ^^^ (~~~e &&& g)
def majority (a b c : Word) := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def extendSchedule (words : Array Word) (i : Nat) : Array Word :=
  words.push (smallSigma1 words[i-2]! + words[i-7]! + smallSigma0 words[i-15]! + words[i-16]!)

def messageSchedule (block : Block) : Array Word :=
  (List.range 64).foldl (fun words i => extendSchedule words (16+i)) block.toArray

structure State where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word
  deriving DecidableEq

def initial : State :=
  ⟨sha512InitialWord 0, sha512InitialWord 1, sha512InitialWord 2, sha512InitialWord 3,
    sha512InitialWord 4, sha512InitialWord 5, sha512InitialWord 6, sha512InitialWord 7⟩

def round (w k : Word) (s : State) : State :=
  let t1 := s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w
  let t2 := bigSigma0 s.a + majority s.a s.b s.c
  ⟨t1+t2, s.a, s.b, s.c, s.d+t1, s.e, s.f, s.g⟩

def State.addWords (x y : State) : State :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d, x.e+y.e, x.f+y.f, x.g+y.g, x.h+y.h⟩

def compress (block : Block) (state : State) : State :=
  let words := messageSchedule block
  let mixed := (List.finRange 80).foldl (fun s i => round words[i.val]! (roundConstant i) s) state
  state.addWords mixed

def State.words (s : State) : Vector Word 8 :=
  #v[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

def State.bytes (s : State) : Vector UInt8 64 :=
  Vector.ofFn fun i =>
    (toBE 8 s.words[i.val / 8]!.toNat)[i.val % 8]!

/-- A 32-byte seed requires one SHA-512 padded block. The final
128-bit length field is zero in its high half and is 256 in its low half. -/
def seedBlock (seed : Vector UInt8 32) : Block :=
  Vector.ofFn fun i =>
    if i.val < 4 then
      let octets := (List.range 8).map (fun j => seed[8 * i.val + j]!)
      BitVec.ofNat 64 (ofBE octets)
    else if i.val = 4 then 0x8000000000000000#64
    else if i.val = 15 then 256#64
    else 0#64

def hashSeed (seed : Vector UInt8 32) : Vector UInt8 64 :=
  (compress (seedBlock seed) initial).bytes

end Crypto.Reference.SHA512Block
