import Proofs.BlsSimpleSwu.X86Capture
import Proofs.HMACSHA256.X86Return

namespace Crypto.BlsSimpleSwu.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_live restored_status)

def ReturnLane (success : Bool) : List Instr :=
  ⟨.mov .d (.reg .rax) (.imm (if success then 0 else 10)), 5⟩ :: returnCode 888#64 7

set_option maxRecDepth 30000 in
theorem return_shape (adx : Bool) :
    ((code adx).drop 266).take 9 = ReturnLane true ∧ (code adx).drop 275 = ReturnLane false := by
  cases adx <;> decide +kernel

def statusSet (ok : Bool) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax (if ok then 0#64 else 10#64), rip := s.rip + 5#64}

theorem status_effect (ok : Bool) (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 10)), 5⟩ s = statusSet ok s := by
  cases ok <;> rw [step_mov_reg_imm .d .rax _ (show Live s from live)] <;> rfl

theorem return_effect (ok : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 888#64 + 48#64)) = true) :
    let out := execute (ReturnLane ok) s
    out.regs.get .rax = (if ok then 0#64 else 10#64) ∧
    out.regs.get .rsp = s.regs.get .rsp + 888#64 + 48#64 + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp + 888#64 + 48#64) ∧
    out.mem = s.mem ∧ out.ms = none := by
  let mid := statusSet ok s
  have stack : mid.regs.get .rsp = s.regs.get .rsp := by simp [mid, statusSet, Regs.get_set_ne]
  have mem : mid.mem = s.mem := rfl
  have midLive : mid.ms = none := live
  have target' : canonical (mid.mem.readSize .q (mid.regs.get .rsp + 888#64 + 48#64)) = true := by
    rw [stack, mem]; exact target
  change (execute (ReturnLane ok) s).regs.get .rax = _ ∧ _
  have run : execute (ReturnLane ok) s = execute (returnCode 888#64 7) mid := by
    change execute (returnCode 888#64 7) (step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 10)), 5⟩ s) = _
    rw [status_effect ok s live]
  rw [run, Crypto.Poly1305.X86_64.caller_leave_execution mid 888#64 7 midLive target']
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link mid 888#64 7
  refine ⟨?_, ?_, ?_, ?_, (restored_live ..).trans midLive⟩
  · rw [restored_status]; simp [mid, statusSet]
  · rw [sp, stack]
    bv_omega
  · rw [pc, stack, mem]
  · exact memory.trans mem

theorem return_saved (ok : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 888#64 + 48#64)) = true)
    (i : Fin 6) :
    (execute (ReturnLane ok) s).regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + 888#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  let mid := statusSet ok s
  have stack : mid.regs.get .rsp = s.regs.get .rsp := by simp [mid, statusSet, Regs.get_set_ne]
  have mem : mid.mem = s.mem := rfl
  have midLive : mid.ms = none := live
  have target' : canonical (mid.mem.readSize .q (mid.regs.get .rsp + 888#64 + 48#64)) = true := by
    rw [stack, mem]; exact target
  change (execute (returnCode 888#64 7)
    (step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 10)), 5⟩ s)).regs.get _ = _
  rw [status_effect ok s live]
  change (execute (returnCode 888#64 7) mid).regs.get _ = _
  rw [Crypto.Poly1305.X86_64.caller_leave_execution mid 888#64 7 midLive target',
    Crypto.HMACSHA256.X86_64.restored_register, stack, mem]

#print axioms return_shape
#print axioms status_effect
#print axioms return_effect
#print axioms return_saved

end Crypto.BlsSimpleSwu.X86_64
