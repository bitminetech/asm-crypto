import Proofs.KzgComputeCellsAndKzgProofs.RISCVControl
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar move near_call_pc near_call_reg near_call_mem)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp)

@[local simp] private theorem register_projection
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : Reg) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def saved (s : CPU) : CPU :=
  let u := framed 0 s
  (((((((u.put 9#5 (u.reg 10#5)).put 18#5 (u.reg 11#5)).put 19#5 (u.reg 12#5)).put
    20#5 (u.reg 13#5)).put 21#5 (u.reg 14#5)).put
    5#5 2097152).put 6#5 (u.mem.read64 (u.reg 12#5))).advance 18

theorem enter_effect (s : CPU) : runCode enterCode s = saved s := by
  rw [enterCode,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append]
  have lifted (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
      runCode (ops.map Op.core) u = Crypto.Kzg.FrInverse.RISCV64.run ops u := by
    induction ops generalizing u with
    | nil => rfl
    | cons head tail ih => exact ih (head.step u)
  rw [lifted, Crypto.Kzg.FrInverse.RISCV64.frame_effect]
  simp (config := {decide := true}) [saved, runCode,  move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,  reg_zero, BitVec.zero_add]

  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, BitVec.add_assoc, reg_zero]
  all_goals try rw [show (framed 0 s).reg 0#5 = 0#64 from reg_zero _, BitVec.zero_add]

  all_goals rfl

theorem checked_pc (s : CPU) :
    (runCode (enterCode ++ [capacityBranch]) s).pc =
      (framed 0 s).pc + if ((framed 0 s).mem.read64 ((framed 0 s).reg 12#5)).toNat < 2097152
        then 110#64 else 22#64 := by
  rw [Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,enter_effect]
  change (capacityBranch.step (saved s)).pc = _
  rw [capacity_effect _ (by simp (config := {decide := true}) [saved,Crypto.RISCV64.reg_advance,reg_put])]
  simp (config := {decide := true}) [saved,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,reg_put,
    Crypto.RISCV64.pc_put,BitVec.add_assoc]
  split <;> rfl

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
