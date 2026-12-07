import Proofs.BlsG1Compress.X86AffineMemory
import Proofs.BlsG1Compress.ChildEncoding

namespace Crypto.BlsG1Compress.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside frame_base_end)
open Crypto.BlsFpMul.X86_64 (readLimbs)

local notation "bytesBase" => Crypto.BlsFpToBytes.X86_64.canonicalBase
local notation "signBase" => Crypto.BlsFpSignBit.X86_64.canonicalBase
local notation "mulBase" => Crypto.BlsFpCanonical.X86_64.multiplyBase

theorem to_bytes_multiply (base : Val) :
    mulBase (bytesBase (Callee.toBytes.base base)) = Crypto.BlsFpInverse.X86_64.multiplyAt (inverseAddress base) := by
  have left : BitVec.ofInt 64 x86ToBytesDelta + BitVec.ofInt 64 Crypto.BlsFpToBytes.x86CanonicalDelta +
      BitVec.ofInt 64 Crypto.BlsFpCanonical.x86MulDelta = BitVec.ofInt 64 (-14160) := by decide +kernel
  have right : BitVec.ofInt 64 x86AffineDelta + BitVec.ofInt 64 Crypto.BlsG1Affine.x86InverseDelta +
      BitVec.ofInt 64 Crypto.BlsFpInverse.x86PowDelta + BitVec.ofInt 64 Crypto.BlsFpPow.x86MulDelta =
      BitVec.ofInt 64 (-14160) := by decide +kernel
  change base + BitVec.ofInt 64 x86ToBytesDelta + BitVec.ofInt 64 Crypto.BlsFpToBytes.x86CanonicalDelta +
    BitVec.ofInt 64 Crypto.BlsFpCanonical.x86MulDelta =
    base + BitVec.ofInt 64 x86AffineDelta + BitVec.ofInt 64 Crypto.BlsG1Affine.x86InverseDelta +
    BitVec.ofInt 64 Crypto.BlsFpInverse.x86PowDelta + BitVec.ofInt 64 Crypto.BlsFpPow.x86MulDelta
  bv_omega

theorem sign_bit_multiply (base : Val) :
    mulBase (signBase (Callee.signBit.base base)) = mulBase (bytesBase (Callee.toBytes.base base)) := by
  have delta : BitVec.ofInt 64 x86SignBitDelta + BitVec.ofInt 64 Crypto.BlsFpSignBit.x86CanonicalDelta =
      BitVec.ofInt 64 x86ToBytesDelta + BitVec.ofInt 64 Crypto.BlsFpToBytes.x86CanonicalDelta := by decide +kernel
  change base + BitVec.ofInt 64 x86SignBitDelta + BitVec.ofInt 64 Crypto.BlsFpSignBit.x86CanonicalDelta +
    BitVec.ofInt 64 Crypto.BlsFpCanonical.x86MulDelta =
    base + BitVec.ofInt 64 x86ToBytesDelta + BitVec.ofInt 64 Crypto.BlsFpToBytes.x86CanonicalDelta +
    BitVec.ofInt 64 Crypto.BlsFpCanonical.x86MulDelta
  bv_omega

theorem bytes_pool (base : Val) : Crypto.BlsFpToBytes.X86_64.constantsRegion (Callee.toBytes.base base) = modulusArea base := by
  unfold Crypto.BlsFpToBytes.X86_64.constantsRegion Crypto.BlsFpCanonical.X86_64.constantsRegion
    modulusArea Crypto.BlsFpInverse.X86_64.poolArea
  rw [to_bytes_multiply]

theorem sign_pool (base : Val) : Crypto.BlsFpSignBit.X86_64.constantsRegion (Callee.signBit.base base) = modulusArea base := by
  unfold Crypto.BlsFpSignBit.X86_64.constantsRegion Crypto.BlsFpCanonical.X86_64.constantsRegion
    modulusArea Crypto.BlsFpInverse.X86_64.poolArea
  rw [sign_bit_multiply, to_bytes_multiply]

theorem field_launch {base : Val} (c : Invocation base) {s : Cpu} {child : Callee}
    (cur : Cursor base c.cpu s (child.offset - child.argumentBytes)) :
    stack (entered child s) = stack c.cpu - 176#64 := by
  have en := enter_effect child base s cur.pc cur.live (c.childCanonical child)
  rw [stack, en.stack, show s.regs.get .rsp = _ from cur.stack, BitVec.sub_sub]
  rfl

theorem stack_280 (top : Val) (origin : Cpu) (atTop : top = stack origin - 176#64) :
    (⟨top - 280#64, 280⟩ : Region) = regionSlice (frame origin) 928 280 := by
  rw [atTop, BitVec.sub_sub, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem stack_288 (top : Val) (origin : Cpu) (atTop : top = stack origin - 176#64) :
    (⟨top - 280#64, 288⟩ : Region) = regionSlice (frame origin) 928 288 := by
  rw [atTop, BitVec.sub_sub, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem child_stack_aligned {base : Val} (c : Invocation base) {s : Cpu} {child : Callee}
    (cur : Cursor base c.cpu s (child.offset - child.argumentBytes)) : (stack (entered child s)).toNat % 16 = 8 := by
  have raw := field_launch c cur
  have nat : (stack (entered child s)).toNat + 176 = (stack c.cpu).toNat := by
    rw [raw]
    exact frame_base_end _ 176 (by have := c.stackAvailable; omega)
  have := c.stackAlign
  omega

theorem workspace_aligned {base : Val} (c : Invocation base) :
    (affineX c.cpu).base.toNat % 8 = 0 ∧ (affineY c.cpu).base.toNat % 8 = 0 ∧ (signArea c.cpu).base.toNat % 8 = 0 := by
  have reserved : 168 ≤ (stack c.cpu).toNat := by have := c.stackAvailable; omega
  have noWrap := frame_base_end (stack c.cpu) 168 reserved
  have aligned := c.stackAlign
  rw [affine_x_eq, affine_y_eq, sign_area_eq]
  change (stack c.cpu - 168#64).toNat % 8 = 0 ∧
    ((stack c.cpu - 168#64) + 48#64).toNat % 8 = 0 ∧ ((stack c.cpu - 168#64) + 96#64).toNat % 8 = 0
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem fields_valid {base : Val} (c : Invocation base) {s : Cpu}
    (value : ((readLimbs s.mem (affineX c.cpu).base).value, (readLimbs s.mem (affineY c.cpu).base).value) =
      Crypto.BlsG1Affine.reference (point c.cpu)) :
    (readLimbs s.mem (affineX c.cpu).base).value < Crypto.BlsFpNeg.modulus ∧
      (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus := by
  have encoded := affine_words (point c.cpu) (readLimbs s.mem (affineX c.cpu).base).bytes
    (readLimbs s.mem (affineY c.cpu).base).bytes (by simpa only [Crypto.BlsFpNeg.ofLE_words] using value)
  simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFpNeg.ofLE_words] using And.intro encoded.1 encoded.2.1

end Crypto.BlsG1Compress.X86_64
