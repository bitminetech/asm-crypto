import Proofs.BlsG1InSubgroup.RISCVWrapperCode
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core)
open Crypto.Poly1305.RISCV64 (scalar execute callerEnter callerLeave frameSlotAddress
  caller_return_slot caller_return_memory caller_return_stack caller_return_pc)

private def capturePointers : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]

theorem capture_code : wrapperSpan 0 16 = ((callerEnter 336) ++ capturePointers).map Op.core := by
  decide +kernel

theorem release_code : wrapperSpan 112 15 = (callerLeave 336).map Op.core := by
  decide +kernel

theorem capture_pointers (s : CPU) :
    let out := execute capturePointers s
    out.reg 9 = s.reg 10 ∧ out.reg 18 = s.reg 11 ∧ out.reg 2 = s.reg 2 ∧ out.mem = s.mem ∧
      out.pc = s.pc + 4#64 := by
  simp [execute, capturePointers, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, reg_put, reg_advance, Crypto.RISCV64.pc_advance, BitVec.add_assoc]
  rfl

theorem release_effect (s : CPU) :
    let out := runDecoded (wrapperSpan 112 15) s
    out.mem = s.mem ∧ out.reg 2 = s.reg 2 + 448#64 ∧
      out.pc = s.mem.read64 (s.reg 2 + 336#64) &&& ~~~(1 : Addr) ∧
      ∀ slot : FrameSlot, slot ∈ frameSlots →
        out.reg slot.register = s.mem.read64 (frameSlotAddress 336 s slot) := by
  rw [release_code, run_core]
  exact ⟨caller_return_memory 336 s, caller_return_stack 336 s, caller_return_pc 336 s,
    caller_return_slot 336 s⟩

#print axioms capture_code
#print axioms capture_pointers
#print axioms release_effect

end Crypto.BlsG1InSubgroup.RISCV64
