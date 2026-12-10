import Proofs.BlsG1Mul.RISCVStandardBlocks
import Proofs.BlsG1Double.RISCVStandardReturn

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def zeroStatus : List Op := [scalar (.addi 10 0 0) 2]
def reload : List Op :=
  frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 432 slot))
    (if (savedOffset 432 slot).toNat < 512 then 2 else 4))
def finish : List Op := [scalar (.addi 2 2 544) 4, scalar .ret 2]
def release := reload ++ finish

theorem leave_shape : leave = zeroStatus ++ release := by decide +kernel

theorem zero_status_effect (s : CPU) :
    let t := execute zeroStatus s
    t.reg 10#5 = 0#64 ∧ t.mem = s.mem ∧ t.pc = s.pc + 2#64 ∧
    ∀ r, r ≠ 10#5 → t.reg r = s.reg r := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  have effect : execute zeroStatus s = (s.advance 2).put 10#5 0#64 := by
    simp (config := {decide := true}) [zeroStatus, execute, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    rw [zero]
  rw [effect]
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  · intro r different
    simp only [Crypto.RISCV64.reg_put, if_neg different, Crypto.RISCV64.reg_advance]
    split
    · next zeroReg => subst r; exact (Crypto.RISCV64.reg_zero s).symm
    · rfl

#print axioms leave_shape
#print axioms zero_status_effect
end Crypto.BlsG1Mul.Standard.RISCV64
