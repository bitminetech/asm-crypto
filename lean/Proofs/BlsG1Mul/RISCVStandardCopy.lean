import Proofs.BlsG1Mul.RISCVStandardBlocks

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem copy_exact :
    initCopy = roundCopy ∧ roundCopy =
      [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
       scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
       scalar (.branch .ne 7 0 (-14#64)) 4] := by decide +kernel

def copyTransfer : List Op := roundCopy.take 2
def copyControl : List Op := roundCopy.drop 2

theorem copy_split : roundCopy = copyTransfer ++ copyControl := by
  exact (List.take_append_drop 2 roundCopy).symm

theorem transfer_exact : copyTransfer =
    [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4] := by
  rw [copyTransfer, copy_exact.2]
  rfl

theorem control_exact : copyControl =
    [scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
     scalar (.branch .ne 7 0 (-14#64)) 4] := by
  rw [copyControl, copy_exact.2]
  rfl

theorem transfer_memory (s : CPU) :
    (execute copyTransfer s).mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5)) := by
  simp (config := {decide := true}) [transfer_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]

def copyAdvance := copyControl.take 3
def copyBranch := copyControl.drop 3

theorem control_split : copyControl = copyAdvance ++ copyBranch :=
  (List.take_append_drop 3 copyControl).symm

theorem copy_advance_exact : copyAdvance =
    [scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2,
     scalar (.addi 7 7 (-1#64)) 2] := by
  rw [copyAdvance, control_exact]
  rfl

theorem copy_branch_exact : copyBranch = [scalar (.branch .ne 7 0 (-14#64)) 4] := by
  rw [copyBranch, control_exact]
  rfl

theorem advance_memory (s : CPU) : (execute copyAdvance s).mem = s.mem := by
  simp (config := {decide := true}) [copy_advance_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg]

theorem branch_memory (s : CPU) : (execute copyBranch s).mem = s.mem := by
  simp (config := {decide := true}) [copy_branch_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg]
  split <;> rfl

theorem control_memory (s : CPU) : (execute copyControl s).mem = s.mem := by
  rw [control_split]
  simp only [execute, List.foldl_append]
  change (execute copyBranch (execute copyAdvance s)).mem = _
  rw [branch_memory, advance_memory]

theorem copy_memory (s : CPU) :
    (execute roundCopy s).mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5)) := by
  rw [copy_split]
  simp only [execute, List.foldl_append]
  change (execute copyControl (execute copyTransfer s)).mem = _
  rw [control_memory, transfer_memory]

#print axioms copy_exact
#print axioms copy_memory
end Crypto.BlsG1Mul.Standard.RISCV64
