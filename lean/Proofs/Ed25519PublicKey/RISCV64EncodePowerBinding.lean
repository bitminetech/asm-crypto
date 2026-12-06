import Proofs.Ed25519PublicKey.RISCV64PowerTableBinding
import Proofs.Ed25519PublicKey.RISCV64EncodePublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)

private theorem encodePowerEntry_output (s : CPU) :
    (encodePowerEntry s).reg 10#5 = (encodePowerEntry s).reg 2#5 := by
  rw [encodePowerEntry_stack]
  simp (config := {decide := true}) [encodePowerEntry, encodePowerCall, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance]

set_option maxRecDepth 8192 in
private theorem encodePowerEntry_pc (s : CPU) : (encodePowerEntry s).pc = s.pc + 784#64 := by
  change (encodeSaved s).pc + 2#64 + 4#64 + 4#64 + 4#64 + 738#64 = _
  rw [savedCursor]
  simp only [BitVec.add_assoc]
  rfl

theorem encodePowerEntry_pcEven (s : CPU) (aligned : s.pc.toNat % 2 = 0) :
    (encodePowerEntry s).pc.toNat % 2 = 0 := by
  rw [encodePowerEntry_pc]
  exact evenPlus _ _ aligned (by decide)

private theorem encodePowerEntry_linkEven (s : CPU) (aligned : s.pc.toNat % 2 = 0) :
    ((encodePowerEntry s).reg 1#5).toNat % 2 = 0 := by
  rw [encodedPowerLink, savedCursor, BitVec.add_assoc]
  exact evenPlus _ _ aligned (by decide)

def encodePower_reference (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (input : PowerInputCopyGeometry (encodePowerEntry s)) (table : PowerTableBinding (encodePowerEntry s)) :
    PowerReferenceInput (powerEntered (encodePowerEntry s))
      (fieldAt (encodePowerEntry s) ((encodePowerEntry s).reg 11#5)) :=
  powerReference_fromInput (encodePowerEntry s) (encodePowerEntry_pcEven s aligned) input table

set_option maxRecDepth 8192 in
theorem encodePower_frame (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (input : PowerInputCopyGeometry (encodePowerEntry s)) :
    SavedCallerReturn (encodePowerEntry s) (powerCopied (encodePowerEntry s)) :=
  powerSavedCallerReturn_fromCallerStack (encodePowerEntry s) (encodePowerEntry_pcEven s aligned)
    (encodePowerEntry_linkEven s aligned) (encodePowerEntry_output s) input.snapshot

set_option maxRecDepth 8192 in
theorem encodePower_abi (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (input : PowerInputCopyGeometry (encodePowerEntry s)) :
    PointCoreABI (encodePowerEntry s) (encodeReciprocal s) :=
  powerReturned_abi (encodePowerEntry s) (powerEntered_roundGeometry (encodePowerEntry s) (encodePowerEntry_pcEven s aligned))
    (encodePower_frame s aligned input)

end Crypto.Ed25519.PublicKey.RISCV64
