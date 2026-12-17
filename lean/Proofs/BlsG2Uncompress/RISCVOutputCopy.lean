import Proofs.BlsG2Uncompress.RISCVEntry
import Proofs.BlsFp12Conjugate.RISCVCopy
import Proofs.BlsG2Uncompress.OutputBytes

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop copy_prefix_effect)

def outputSetup : List Op := [move 29 2, move 30 18, insn (.addi 7 0 36) 4]
def outputCopy : List Op := outputSetup ++ copyLoop

theorem output_copy_code : (code.drop 142).take 9 = outputCopy := by decide +kernel

set_option maxRecDepth 15000 in
theorem output_setup_effect (s : CPU) :
    let t := execute outputSetup s
    t.reg 29#5 = s.reg 2#5 ∧ t.reg 30#5 = s.reg 18#5 ∧ t.reg 7#5 = 36#64 ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [outputSetup, execute, insn, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  exact Crypto.RISCV64.reg_zero s

set_option maxHeartbeats 3000000 in
theorem copied_output (s : CPU)
    (sourceValid : (copiedRegion (s.reg 2#5) 36).Valid)
    (destValid : (copiedRegion (s.reg 18#5) 36).Valid)
    (separate : (copiedRegion (s.reg 18#5) 36).Disjoint (copiedRegion (s.reg 2#5) 36)) :
    let t := execute outputSetup s
    (runCopy t 36).mem = copyWords s.mem (s.reg 18#5) (s.reg 2#5) 36 ∧
      (runCopy t 36).reg 2#5 = s.reg 2#5 := by
  let t := execute outputSetup s
  obtain ⟨src, dst, count, stack, mem⟩ := output_setup_effect s
  change t.reg 29#5 = s.reg 2#5 at src
  change t.reg 30#5 = s.reg 18#5 at dst
  change t.reg 7#5 = 36#64 at count
  change t.reg 2#5 = s.reg 2#5 at stack
  change t.mem = s.mem at mem
  have facts := copy_prefix_effect t count (by simpa [target, dst] using destValid)
    (by simpa [source, src] using sourceValid)
    (Or.inr (by simpa [target, source, dst, src] using separate)) 36 (by decide)
  refine ⟨?_, facts.stack.trans stack⟩
  simpa [target, source, dst, src, mem] using facts.memory

theorem output_coordinate (s : CPU)
    (sourceValid : (copiedRegion (s.reg 2#5) 36).Valid)
    (destValid : (copiedRegion (s.reg 18#5) 36).Valid)
    (separate : (copiedRegion (s.reg 18#5) 36).Disjoint (copiedRegion (s.reg 2#5) 36))
    (coordinate : Fin 6) :
    (Crypto.BlsFpNeg.ARM64.readWords (runCopy (execute outputSetup s) 36).mem
      (s.reg 18#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes =
    (Crypto.BlsFpNeg.ARM64.readWords s.mem
      (s.reg 2#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes := by
  rw [(copied_output s sourceValid destValid separate).1]
  exact congrArg Crypto.BlsFpNeg.Words.bytes (Crypto.BlsG2Uncompress.copied_coordinates _ _ _ coordinate)

theorem output_outside (s : CPU)
    (sourceValid : (copiedRegion (s.reg 2#5) 36).Valid)
    (destValid : (copiedRegion (s.reg 18#5) 36).Valid)
    (separate : (copiedRegion (s.reg 18#5) 36).Disjoint (copiedRegion (s.reg 2#5) 36))
    (p : BitVec 64) (outside : ¬(copiedRegion (s.reg 18#5) 36).Contains p) :
    (runCopy (execute outputSetup s) 36).mem.cells p = s.mem.cells p := by
  rw [(copied_output s sourceValid destValid separate).1]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ destValid p outside

#print axioms output_copy_code
#print axioms output_setup_effect
#print axioms copied_output
#print axioms output_coordinate
#print axioms output_outside

end Crypto.BlsG2Uncompress.RISCV64
