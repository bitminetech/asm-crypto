import Reference.X25519Invert

namespace Crypto.X25519

open Crypto.X25519.Add (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- RFC 7748 scalar decoding on every 32-byte string. -/
def decodeScalar (bytes : FieldElement) : Nat :=
  2 ^ 254 + 8 * ((ofLE bytes / 8) % 2 ^ 251)

/-- RFC 7748 leaves noncanonical encodings available after clearing bit 255. -/
def decodeU (bytes : FieldElement) : Nat := ofLE bytes % 2 ^ 255

def addMod (x y : Nat) : Nat := (x + y) % modulus
def subMod (x y : Nat) : Nat := (x % modulus + modulus - y % modulus) % modulus
def mulMod (x y : Nat) : Nat := (x * y) % modulus
def squareMod (x : Nat) : Nat := mulMod x x

structure LadderState where
  x2 : Nat
  z2 : Nat
  x3 : Nat
  z3 : Nat
  previousBit : Bool

def LadderState.initial (u : Nat) : LadderState := ⟨1, 0, u, 1, false⟩

def LadderState.swap (state : LadderState) (exchange : Bool) : LadderState :=
  if exchange then
    { state with x2 := state.x3, z2 := state.z3, x3 := state.x2, z3 := state.z2 }
  else state

/-- A Montgomery differential addition and doubling with the RFC 7748 swap. -/
def ladderStep (u : Nat) (bit : Bool) (state : LadderState) : LadderState :=
  let current := state.swap (state.previousBit != bit)
  let a := addMod current.x2 current.z2
  let aa := squareMod a
  let b := subMod current.x2 current.z2
  let bb := squareMod b
  let e := subMod aa bb
  let c := addMod current.x3 current.z3
  let d := subMod current.x3 current.z3
  let da := mulMod d a
  let cb := mulMod c b
  { x2 := mulMod aa bb
    z2 := mulMod e (addMod aa (mulMod 121665 e))
    x3 := squareMod (addMod da cb)
    z3 := mulMod u (squareMod (subMod da cb))
    previousBit := bit }

def ladderIter (advance : Nat → LadderState → LadderState) : Nat → LadderState → LadderState
  | 0, state => state
  | n + 1, state => ladderIter advance n (advance n state)

def ladderRemaining (scalar u : Nat) : Nat → LadderState → LadderState :=
  ladderIter (fun n => ladderStep u (scalar.testBit n))

def ladder (scalar u : Nat) : LadderState :=
  let coordinate := u % modulus
  let final := ladderRemaining scalar coordinate 255 (LadderState.initial coordinate)
  final.swap final.previousBit

/-- This modular exponentiation has a checked equality to the RFC power. -/
def affine (state : LadderState) : Nat :=
  mulMod state.x2 (Invert.powerRounds state.z2 255 Invert.exponent)

def sharedCoordinate (scalar u : FieldElement) : Nat :=
  affine (ladder (decodeScalar scalar) (decodeU u))

/-- The library's zero-status path leaves the output buffer unchanged. -/
def reference (scalar u : FieldElement) : Option FieldElement :=
  let value := sharedCoordinate scalar u
  if value = 0 then none else some (toLE 32 value)

theorem decoded_scalar_bound (bytes : FieldElement) :
    2 ^ 254 ≤ decodeScalar bytes ∧ decodeScalar bytes < 2 ^ 255 ∧ decodeScalar bytes % 8 = 0 := by
  have low := Nat.mod_lt (ofLE bytes / 8) (by decide : 0 < 2 ^ 251)
  unfold decodeScalar
  omega

theorem decoded_u_bound (bytes : FieldElement) : decodeU bytes < 2 ^ 255 :=
  Nat.mod_lt _ (by decide)

theorem affine_correct (state : LadderState) :
    affine state = (state.x2 * state.z2 ^ Invert.exponent) % modulus := by
  exact (Nat.ModEq.refl state.x2).mul
    (Invert.powerRounds_correct state.z2 255 Invert.exponent (by decide +kernel))

end Crypto.X25519
