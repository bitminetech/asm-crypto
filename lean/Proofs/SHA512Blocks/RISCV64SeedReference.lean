import Proofs.SHA512Blocks.RISCV64SeedFinalFrame
import Proofs.SHA512Block.RISCV64SeedOutputReference

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Block (Word compress initial seedBlock hashSeed)
open Crypto.Reference.SHA512Blocks (readState compressBlocks sha512Blocks)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem resetEffect (s : CPU) :
    (execute resetIndexCode s).reg 5#5 = 0#64 ∧ (execute resetIndexCode s).mem = s.mem := by
  refine ⟨?_, rfl⟩
  simp (config := {decide := true}) [resetIndexCode, execute, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  exact Crypto.RISCV64.reg_zero s

set_option maxRecDepth 8192 in
theorem emitted_reference (s : CPU) (seed : Vector UInt8 32)
    (inv : FixedFinalPlacement s)
    (blocks : argumentBlocks (snapshot (compressorEntry s) 1#64) = [seedBlock seed])
    (initialHash : readState (snapshot (compressorEntry s) 1#64).state = initial)
    (context : (digestEntry s).reg 8#5 = (compressorEntry s).reg 10#5)
    (disjoint : DigestDisjoint (digestEntry s)) (i : Fin 64) :
    (emittedSeed s).mem.read8 ((digestEntry s).reg 9#5 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
  let entry := compressorEntry s
  let ready := digestEntry s
  let reference := compress (seedBlock seed) initial
  have reset := resetEffect (compressorReturned s)
  have outputView : DigestEmitView ready (emittedSeed s) 8 := emitDigest_effect ready reset.1 disjoint 8 (by decide)
  apply digestOutput_reference ready (emittedSeed s) reference outputView _ i
  intro j
  have word := (inv.compressor.reference j).2
  change (compressorReturned s).mem.read64 (entry.reg 10#5 + wordOffset j.val) =
    (compressBlocks (readState (snapshot entry 1#64).state) (argumentBlocks (snapshot entry 1#64))).words.get j at word
  rw [blocks, initialHash] at word
  have mem : ready.mem = (compressorReturned s).mem := reset.2
  rw [hashValue, hashSlot, context, mem]
  exact word

end Crypto.SHA512Blocks.RISCV64.Caller
