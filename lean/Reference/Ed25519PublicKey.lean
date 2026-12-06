import Reference.SHA512Block
import Reference.X25519Invert

namespace Crypto.Ed25519.PublicKey

open Crypto.X25519.Add (FieldElement modulus)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.X25519.Invert (powerRounds exponent)
open EthLib.Base.ByteOrder (ofLE toLE)

def reduce (a : Nat) := a % modulus
def plus (a b : Nat) := reduce (a + b)
def minus (a b : Nat) := reduce (reduce a + modulus - reduce b)
def times (a b : Nat) := reduce (a * b)
def square (a : Nat) := times a a

def inverse (a : Nat) : Nat := powerRounds a 255 exponent % modulus

/-- Edwards25519's coefficient is -121665/121666 in the prime field. -/
def coefficient := minus 0 (times 121665 (inverse 121666))

structure ExtendedPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving DecidableEq

def neutral : ExtendedPoint := ⟨0, 1, 1, 0⟩

/-- RFC 8032 §5.1 specifies the even x above the basepoint's y = 4/5. -/
def basePoint : ExtendedPoint :=
  let x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  let y := times 4 (inverse 5)
  ⟨x, y, 1, times x y⟩

/-- Complete addition in the RFC's extended coordinate representation. -/
def add (p q : ExtendedPoint) : ExtendedPoint :=
  let a := times (minus p.y p.x) (minus q.y q.x)
  let b := times (plus p.y p.x) (plus q.y q.x)
  let c := times (times p.t (plus coefficient coefficient)) q.t
  let d := times (plus p.z p.z) q.z
  let e := minus b a
  let f := minus d c
  let g := plus d c
  let h := plus b a
  ⟨times e f, times g h, times f g, times e h⟩

/-- RFC 8032 §5.1.4 gives this dedicated doubling formula. -/
def double (p : ExtendedPoint) : ExtendedPoint :=
  let a := square p.x
  let b := square p.y
  let c := plus (square p.z) (square p.z)
  let h := plus a b
  let e := minus h (square (plus p.x p.y))
  let g := minus a b
  let f := plus c g
  ⟨times e f, times g h, times f g, times e h⟩

def scalarMul (point : ExtendedPoint) : Nat → Nat → ExtendedPoint
  | 0, _ => neutral
  | left + 1, n =>
      let d := double (scalarMul point left (n / 2))
      if n % 2 = 1 then add d point else d

def encode (p : ExtendedPoint) : FieldElement :=
  let reciprocal := inverse p.z
  let x := times p.x reciprocal
  let y := times p.y reciprocal
  toLE 32 (y + (x % 2) * 2 ^ 255)

def digestLowerHalf (digest : Vector UInt8 64) : FieldElement :=
  Vector.ofFn fun i => digest[i.val]!

def pruneScalar (digest : Vector UInt8 64) : Nat :=
  let lower := ofLE (digestLowerHalf digest)
  2 ^ 254 + 8 * ((lower / 8) % 2 ^ 251)

def reference (seed : FieldElement) : FieldElement :=
  encode (scalarMul basePoint 256 (pruneScalar (hashSeed seed)))

end Crypto.Ed25519.PublicKey
