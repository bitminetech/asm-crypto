import Proofs.BlsFpSqrt.RISCVEntry
import Proofs.BlsG1Neg.RISCV64CopyLoop

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar decodeChunk)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsG1Neg.RISCV64 (copyWord copyIterations copy_iterations)
open Crypto.BlsG1Neg (copiedMemory)
open Crypto.HMACSHA256.RISCV64 (returnCode return_frame runRange returned_decoded restoredFrame)

def copySetup : List Op :=
  [scalar (.add 29 0 2) 2, scalar (.add 30 0 9) 2, scalar (.addi 7 0 6) 2]

def setStatus (n : Addr) : Op := scalar (.addi 10 0 n) 2
def finish (n : Addr) : List Op := setStatus n :: (returnCode .hkdfExpand).map wrapped

theorem tail_checked : success.mapM decodeChunk = some (copySetup ++ copyWord ++ finish 0) ∧
    failure.mapM decodeChunk = some (finish 10) := by decide +kernel

def copied (s : CPU) : CPU := execute (copySetup ++ copyIterations 6) s

structure Copied (s out : CPU) : Prop where
  pc : out.pc = s.pc + 24#64
  mem : out.mem = copiedMemory 6 s.mem (s.reg 2#5) (s.reg 9#5)

theorem copy_result (s : CPU) : Copied s (copied s) := by
  let ready := execute copySetup s
  have regs : ready.reg 29#5 = s.reg 2#5 ∧ ready.reg 30#5 = s.reg 9#5 ∧
      ready.reg 7#5 = 6#64 ∧ ready.pc = s.pc + 6#64 ∧ ready.mem = s.mem := by
    simp (config := {decide := true}) [ready, copySetup, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
    exact Crypto.RISCV64.reg_zero s
  obtain ⟨src, dst, count, pc, same⟩ := regs
  have result := copy_iterations 6 ready (by decide) count
  unfold copied
  rw [execute_append]
  change Copied s (execute (copyIterations 6) ready)
  constructor
  · rw [result.pc, pc]
    simp [BitVec.add_assoc]
  · rw [result.memory, src, dst, same]

def reported (s : CPU) (n : Addr) : CPU := (s.advance 2).put 10#5 n

theorem report (s : CPU) (n : Addr) : (setStatus n).step s = reported s n := by
  change (s.advance 2).put 10#5 (s.reg 0#5 + n) = _
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  rw [zero, BitVec.zero_add]
  rfl

theorem run_finish (s : CPU) (n : Addr) :
    execute (finish n) s = restoredFrame .hkdfExpand (reported s n) := by
  have cons (a : Op) (tail : List Op) (v : CPU) : execute (a :: tail) v = execute tail (a.step v) := rfl
  rw [finish, cons, report, wrapped_code]
  have returned := return_frame .hkdfExpand (reported s n)
  unfold runRange at returned
  rw [returned_decoded] at returned
  exact Option.some.inj returned

end Crypto.BlsFpSqrt.RISCV64
