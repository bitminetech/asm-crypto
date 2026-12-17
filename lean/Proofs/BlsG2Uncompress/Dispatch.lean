import Proofs.BlsG2Uncompress.ReferenceAgreement

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2200000
namespace Crypto.BlsG2Uncompress

open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp Fp2 tailAllZero)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsG2Neg (Point)

/-- Infinity is written as (1, 1, 0) in the Montgomery representation. -/
def infinityPoint : Point := ⟨one, one, packed (0, 0)⟩

theorem infinity_point :
    encodePoint EthLib.Cryptography.Bls.G1.zero = infinityPoint := by
  change Point.mk (coordinate Fp2.one) (coordinate Fp2.one) (coordinate EthLib.Cryptography.Fp2.zero) = _
  rw [← one_eq]
  change Point.mk one one ⟨toLE 48 (fromFp Fp.zero), toLE 48 (fromFp Fp.zero)⟩ = _
  rw [show fromFp Fp.zero = 0 by decide +kernel]
  rfl

/-- The three implementations load one byte, test flags 7 and 6, and consult
    bit 5 only after the square root succeeds. -/
def HeaderFacts (b : BitVec 8) : Prop :=
  let h := UInt8.ofBitVec b
  let w := b.zeroExtend 64
  ((h &&& 0x80 = 0) ↔ b.getLsbD 7 = false) ∧
  ((h &&& 0x40 = 0) ↔ b.getLsbD 6 = false) ∧
  ((w &&& 128#64 = 0#64) ↔ b.getLsbD 7 = false) ∧
  ((w &&& 64#64 = 0#64) ↔ b.getLsbD 6 = false) ∧
  ((w = 192#64) ↔ h = 0xc0) ∧
  ((w.setWidth 32 = 192#32) ↔ h = 0xc0) ∧
  (w >>> (5 : Nat)) &&& 1#64 = signWord h ∧
  ((((w.setWidth 32).setWidth 64 >>> (5 : Nat)).setWidth 32).setWidth 64 &&& 1#64) = signWord h

private instance (b : BitVec 8) : Decidable (HeaderFacts b) := by
  unfold HeaderFacts
  infer_instance

theorem header_facts (b : BitVec 8) : HeaderFacts b := by
  have cert : ∀ i : Fin 256, HeaderFacts (BitVec.ofNat 8 i.val) := by decide +kernel
  simpa only [BitVec.ofNat_toNat] using cert ⟨b.toNat, b.isLt⟩

def dispatch (b : BitVec 8) (zeros : Bool) (ordinary : Option Point) : Option Point :=
  if b.getLsbD 7 then
    if b.getLsbD 6 then
      if UInt8.ofBitVec b = 0xc0 ∧ zeros = true then some infinityPoint else none
    else ordinary
  else none

theorem dispatch_eq (bytes : Input) (b : BitVec 8) (head : bytes[0] = UInt8.ofBitVec b) :
    reference bytes = dispatch b (tailAllZero (packBytes bytes) 1)
      (finitePath bytes[0] (BlsFpFromBytes.reference (highBytes bytes))
        (BlsFpFromBytes.reference (lowBytes bytes))) := by
  obtain ⟨compressed, infinityFlag, _⟩ := header_facts b
  cases c : b.getLsbD 7 with
  | false =>
    have invalid : bytes[0] &&& 0x80 = 0 := by rw [head, compressed, c]
    rw [uncompressed bytes invalid]
    simp only [dispatch, c, Bool.false_eq_true, if_false]
  | true =>
    have yes : bytes[0] &&& 0x80 ≠ 0 := by
      rw [head, ne_eq, compressed, c]
      decide
    cases f : b.getLsbD 6 with
    | false =>
      have ordinary : bytes[0] &&& 0x40 = 0 := by rw [head, infinityFlag, f]
      rw [finite_reference bytes yes ordinary]
      simp only [dispatch, c, f, if_true, Bool.false_eq_true, if_false]
    | true =>
      have flag : bytes[0] &&& 0x40 ≠ 0 := by
        rw [head, ne_eq, infinityFlag, f]
        decide
      rw [infinity bytes yes flag, infinity_point, head]
      simp only [dispatch, c, f, if_true]

#print axioms infinity_point
#print axioms header_facts
#print axioms dispatch_eq

end Crypto.BlsG2Uncompress
