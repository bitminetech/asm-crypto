import Proofs.BlsG2Uncompress.RISCVEntry
import Proofs.BlsG2Uncompress.ARMBytes
import Proofs.BlsG2Uncompress.RISCVCopy

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.RISCV64 (CPU reg_put reg_advance pc_put pc_advance)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

def copySetup : List Op :=
  [Crypto.BlsFp6Mul.RISCV64.move 29 9, insn (.addi 30 2 288) 4, insn (.addi 7 0 12) 2]

def encodingCopy : List Op := copySetup ++ Crypto.BlsFp12Conjugate.RISCV64.copyLoop

theorem encoding_copy_code : encodingCopy <:+: code := by decide +kernel

set_option maxRecDepth 15000 in
theorem copy_setup_effect (s : CPU) :
    let t := execute copySetup s
    t.reg 29#5 = s.reg 9#5 ∧ t.reg 30#5 = s.reg 2#5 + 288#64 ∧
    t.reg 7#5 = 12#64 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [copySetup, execute, insn, Crypto.BlsFp6Mul.RISCV64.move,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance]
  exact Crypto.RISCV64.reg_zero s

set_option maxHeartbeats 3000000 in
theorem copied_encoding (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12)) :
    let t := execute copySetup s
    (Crypto.BlsFp12Conjugate.RISCV64.runCopy t 12).mem =
      Crypto.BlsFp12Conjugate.copyWords s.mem (s.reg 2#5 + 288#64) (s.reg 9#5) 12 ∧
    (Crypto.BlsFp12Conjugate.RISCV64.runCopy t 12).reg 2#5 = s.reg 2#5 := by
  let t := execute copySetup s
  obtain ⟨src, dst, count, stack, mem⟩ := copy_setup_effect s
  change t.reg 29#5 = s.reg 9#5 at src
  change t.reg 30#5 = s.reg 2#5 + 288#64 at dst
  change t.reg 7#5 = 12#64 at count
  change t.mem = s.mem at mem
  change t.reg 2#5 = s.reg 2#5 at stack
  have facts := copy_twelve t count (by simpa [Crypto.BlsFp12Conjugate.RISCV64.target, dst] using destValid)
    (by simpa [Crypto.BlsFp12Conjugate.RISCV64.source, src] using sourceValid)
    (Or.inr (by simpa [Crypto.BlsFp12Conjugate.RISCV64.target, Crypto.BlsFp12Conjugate.RISCV64.source, dst, src] using separate)) 12 (by decide)
  refine ⟨?_, facts.stack.trans stack⟩
  simpa [Crypto.BlsFp12Conjugate.RISCV64.target, Crypto.BlsFp12Conjugate.RISCV64.source, dst, src, mem] using facts.memory

def clearFlags : List Op :=
  [insn (.load .byte 5 2 288) 4, insn (.andi 5 5 31) 4, insn (.store .byte 5 2 288) 4]

theorem clear_flags_code : clearFlags <:+: code := by decide +kernel

theorem clear_flags_effect (s : CPU) :
    (execute clearFlags s).mem = s.mem.write8 (s.reg 2#5 + 288#64)
      (s.mem.read8 (s.reg 2#5 + 288#64) &&& 31#8) := by
  simp (config := {decide := true}) [clearFlags, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, reg_put, reg_advance, BitVec.setWidth_and]

theorem masked_encoding (s : CPU) :
    readMemoryBytes (execute clearFlags s).mem (s.reg 2#5 + 288#64) =
      masked (readMemoryBytes s.mem (s.reg 2#5 + 288#64)) := by
  rw [clear_flags_effect]
  exact Crypto.BlsG2Uncompress.ARM64.masked_bytes _ _

/-- The copy loop followed by the mask prepares the reference parser's bytes. -/
theorem prepared_encoding (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12)) :
    let t := Crypto.BlsFp12Conjugate.RISCV64.runCopy (execute copySetup s) 12
    readMemoryBytes (execute clearFlags t).mem (s.reg 2#5 + 288#64) =
      masked (readMemoryBytes s.mem (s.reg 9#5)) := by
  let t := Crypto.BlsFp12Conjugate.RISCV64.runCopy (execute copySetup s) 12
  have facts := copied_encoding s sourceValid destValid separate
  change t.mem = _ ∧ t.reg 2#5 = _ at facts
  change readMemoryBytes (execute clearFlags t).mem (s.reg 2#5 + 288#64) = _
  rw [clear_flags_effect, facts.2, facts.1]
  exact Crypto.BlsG2Uncompress.ARM64.masked_input _ _ _

#print axioms encoding_copy_code
#print axioms copy_setup_effect
#print axioms copied_encoding
#print axioms clear_flags_code
#print axioms clear_flags_effect
#print axioms masked_encoding
#print axioms prepared_encoding

end Crypto.BlsG2Uncompress.RISCV64
