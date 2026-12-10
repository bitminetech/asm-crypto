import Proofs.BlsG1Uncompress.RISCVEntry
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsFp2Mul.RISCVCopy

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.RISCV64 (CPU reg_put reg_advance pc_put pc_advance)
open Crypto.BlsFpNeg.ARM64 (readWords)

def copySetup : List Op :=
  [Crypto.BlsFp6Mul.RISCV64.move 29 9, insn (.addi 30 2 144) 4, insn (.addi 7 0 6) 2]

def encodingCopy : List Op := copySetup ++ Crypto.BlsFp12Conjugate.RISCV64.copyLoop

theorem encoding_copy_code : encodingCopy <:+: code := by decide +kernel

set_option maxRecDepth 15000 in
theorem copy_setup_effect (s : CPU) :
    let t := execute copySetup s
    t.reg 29#5 = s.reg 9#5 ∧ t.reg 30#5 = s.reg 2#5 + 144#64 ∧
    t.reg 7#5 = 6#64 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [copySetup, execute, insn, Crypto.BlsFp6Mul.RISCV64.move,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance, pc_advance]
  exact Crypto.RISCV64.reg_zero s

set_option maxHeartbeats 3000000 in
theorem copied_encoding (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 6)) :
    let t := execute copySetup s
    (Crypto.BlsFp12Conjugate.RISCV64.runCopy t 6).mem =
      Crypto.BlsFp12Conjugate.copyWords s.mem (s.reg 2#5 + 144#64) (s.reg 9#5) 6 ∧
    (Crypto.BlsFp12Conjugate.RISCV64.runCopy t 6).reg 2#5 = s.reg 2#5 := by
  let t := execute copySetup s
  obtain ⟨src, dst, count, stack, mem⟩ := copy_setup_effect s
  change t.reg 29#5 = s.reg 9#5 at src
  change t.reg 30#5 = s.reg 2#5 + 144#64 at dst
  change t.reg 7#5 = 6#64 at count
  change t.mem = s.mem at mem
  change t.reg 2#5 = s.reg 2#5 at stack
  have facts := Crypto.BlsFp2Mul.RISCV64.copy_six t count (by simpa [Crypto.BlsFp12Conjugate.RISCV64.target, dst] using destValid)
    (by simpa [Crypto.BlsFp12Conjugate.RISCV64.source, src] using sourceValid)
    (Or.inr (by simpa [Crypto.BlsFp12Conjugate.RISCV64.target, Crypto.BlsFp12Conjugate.RISCV64.source, dst, src] using separate)) 6 (by decide)
  refine ⟨?_, facts.stack.trans stack⟩
  simpa [Crypto.BlsFp12Conjugate.RISCV64.target, Crypto.BlsFp12Conjugate.RISCV64.source, dst, src, mem] using facts.memory

def clearFlags : List Op :=
  [insn (.load .byte 5 2 144) 4, insn (.andi 5 5 31) 4, insn (.store .byte 5 2 144) 4]

theorem clear_flags_code : clearFlags <:+: code := by decide +kernel

theorem clear_flags_effect (s : CPU) :
    (execute clearFlags s).mem = s.mem.write8 (s.reg 2#5 + 144#64)
      (s.mem.read8 (s.reg 2#5 + 144#64) &&& 31#8) := by
  simp (config := {decide := true}) [clearFlags, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, reg_put, pc_put,
    pc_advance, reg_advance, BitVec.setWidth_and]

theorem masked_encoding (s : CPU) :
    (readWords (execute clearFlags s).mem (s.reg 2#5 + 144#64)).bytes =
      (readWords s.mem (s.reg 2#5 + 144#64)).bytes.set 0
        ((readWords s.mem (s.reg 2#5 + 144#64)).bytes[0] &&& 0x1f) := by
  rw [clear_flags_effect]
  exact Crypto.BlsG1Uncompress.ARM64.masked_bytes _ _
 
/-- The copy loop followed by the mask prepares the reference parser's bytes. -/
theorem prepared_encoding (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 6)) :
    let t := Crypto.BlsFp12Conjugate.RISCV64.runCopy (execute copySetup s) 6
    (readWords (execute clearFlags t).mem (s.reg 2#5 + 144#64)).bytes =
      (readWords s.mem (s.reg 9#5)).bytes.set 0
        ((readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x1f) := by
  let t := Crypto.BlsFp12Conjugate.RISCV64.runCopy (execute copySetup s) 6
  have facts := copied_encoding s sourceValid destValid separate
  change t.mem = _ ∧ t.reg 2#5 = _ at facts
  change (readWords (execute clearFlags t).mem (s.reg 2#5 + 144#64)).bytes = _
  rw [clear_flags_effect, facts.2, facts.1]
  exact Crypto.BlsG1Uncompress.ARM64.masked_input _ _ _

end Crypto.BlsG1Uncompress.RISCV64
