import Proofs.Ed25519PointEncode.X86PowerMemory
import Proofs.Ed25519FePow.X86Equal

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView_read64)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (ofLE)

private theorem powerWordPreserved {base : Val} (c : Invocation base) {area : Region}
    (valid : area.Valid) (readable : ∀ p, area.Contains p → readFootprint base c.cpu p)
    (offset : Nat) (fits : offset + 8 ≤ area.bytes) :
    (powerEntry c.cpu).mem.readSize .q (area.base + BitVec.ofNat 64 offset) =
      c.cpu.mem.readSize .q (area.base + BitVec.ofNat 64 offset) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  have bound : offset + i.val < area.bytes := by have := i.isLt; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have within := caller_region_contains_offset _ valid (offset + i.val) bound
  exact congrArg (fun b => some (none, b)) (powerEntryOutside c _ (fun inside =>
    c.stackShared _ inside (readable _ within)))

theorem powerExponentWords {base : Val} (c : Invocation base) :
    memoryWords (powerEntry c.cpu) (exponentRegion base).base =
      memoryWords c.cpu (exponentRegion base).base := by
  have within (p : Val) (inside : (exponentRegion base).Contains p) :
      readFootprint base c.cpu p := .inr (.inr (.inr (.inr (.inl inside))))
  have word (off : Nat) (fits : off + 8 ≤ 32) := powerWordPreserved c c.exponentFits within off fits
  unfold memoryWords
  have zero := word 0 (by decide)
  simp only [BitVec.add_zero] at zero
  have w8 : (powerEntry c.cpu).mem.readSize .q ((exponentRegion base).base + 8) =
      c.cpu.mem.readSize .q ((exponentRegion base).base + 8) := word 8 (by decide)
  have w16 : (powerEntry c.cpu).mem.readSize .q ((exponentRegion base).base + 16) =
      c.cpu.mem.readSize .q ((exponentRegion base).base + 16) := word 16 (by decide)
  have w24 : (powerEntry c.cpu).mem.readSize .q ((exponentRegion base).base + 24) =
      c.cpu.mem.readSize .q ((exponentRegion base).base + 24) := word 24 (by decide)
  rw [zero, w8, w16, w24]

theorem powerExponentValue {base : Val} (c : Invocation base) :
    Crypto.Ed25519.FePow.X86_64.exponentValue (powerEntry c.cpu) = ofLE inverseExponent := by
  unfold Crypto.Ed25519.FePow.X86_64.exponentValue
  rw [powerExponentIdentity c, powerExponentWords c, c.literal]

end Crypto.Ed25519.PointEncode.X86_64
