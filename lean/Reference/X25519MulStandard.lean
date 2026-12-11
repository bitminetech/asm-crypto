import Reference.X25519Mul

namespace Crypto.X25519.Mul.Standard

open Crypto.X25519.Add (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)

abbrev fieldValue := Crypto.X25519.MulA24.fieldValue

def reference (a b : FieldElement) : EthLib.Cryptography.X25519.Fp :=
  fieldValue a * fieldValue b

/-- A representative is correct precisely when its EthLib field value is the product. -/
theorem representsProduct_iff_fieldValue (a b out : FieldElement) :
    RepresentsProduct a b out ↔ fieldValue out = fieldValue a * fieldValue b := by
  rw [Fin.ext_iff]
  change ofLE out % modulus = (ofLE a * ofLE b) % modulus ↔
    ofLE out % modulus = ((ofLE a % modulus) * (ofLE b % modulus)) % modulus
  rw [Nat.mul_mod (ofLE a) (ofLE b)]

/-- The same EthLib multiplication supplies all four ladder coordinates. -/
theorem ladder_coordinates (u : Crypto.X25519.MulA24.Fp) (bit : Bool)
    (before : EthLib.Cryptography.X25519.LadderState) :
    let s := EthLib.Cryptography.X25519.conditionalSwap (before.swap != bit) before
    let a := s.x2 + s.z2
    let aa := a * a
    let b := s.x2 - s.z2
    let bb := b * b
    let e := aa - bb
    let da := (s.x3 - s.z3) * a
    let cb := (s.x3 + s.z3) * b
    EthLib.Cryptography.X25519.ladderStep u bit before =
      ⟨aa * bb, e * (aa + Crypto.X25519.MulA24.a24 * e),
        (da + cb) * (da + cb), u * ((da - cb) * (da - cb)), bit⟩ := by
  rfl

end Crypto.X25519.Mul.Standard
