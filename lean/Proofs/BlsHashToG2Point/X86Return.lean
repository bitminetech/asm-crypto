import Proofs.BlsHashToG2Point.X86Capture
import Proofs.HMACSHA256.X86Return

namespace Crypto.BlsHashToG2Point.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_live restored_status)

def statusOp : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
def finish := returnCode 8#64 4

set_option maxRecDepth 30000 in
theorem return_shape (adx : Bool) :
    (code adx).drop 54 = statusOp :: finish ∧ (code adx).drop 55 = finish := by
  cases adx <;> decide +kernel

theorem status_effect (s : Cpu) (live : s.ms = none) :
    step statusOp s = {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
  rw [statusOp, step_mov_reg_imm .d .rax _ (show Live s from live)]
  rfl

theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64)) = true) :
    let out := execute finish s
    out.regs.get .rax = s.regs.get .rax ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 + 48#64 + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64) ∧
    out.mem = s.mem ∧ out.ms = none := by
  dsimp only [finish]
  rw [Crypto.Poly1305.X86_64.caller_leave_execution s 8#64 4 live target]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link s 8#64 4
  exact ⟨restored_status .., by rw [sp]; bv_omega, pc, memory, (restored_live ..).trans live⟩

theorem return_saved (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64)) = true)
    (i : Fin 6) :
    (execute finish s).regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  rw [finish, Crypto.Poly1305.X86_64.caller_leave_execution s 8#64 4 live target,
    Crypto.HMACSHA256.X86_64.restored_register]

#print axioms return_shape
#print axioms status_effect
#print axioms return_effect
#print axioms return_saved

end Crypto.BlsHashToG2Point.X86_64
