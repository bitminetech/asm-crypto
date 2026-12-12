import Proofs.Ed25519PointDecode.X86Entry

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_status restored_live restored_stack_and_link restored_register)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.X86_64 (savedReg)

def rejectStatus : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.mov .b (.reg .rax) (.imm 5#64), 2⟩]

set_option maxRecDepth 8192 in
theorem reject_decodes :
    (instructions.drop 182).mapM decode = some (rejectStatus ++ returnCode 360#64 7) := by
  decide +kernel

theorem rejectStatus_effect (s : Cpu) (live : s.ms = none) :
    let t := run rejectStatus s
    t.rip = s.rip + 4#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.get .rax = 5#64 ∧ ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r := by
  simp only [rejectStatus, run, List.foldl_cons, List.foldl_nil, step_xor_reg_reg _ _ _ live]
  rw [step_mov_reg_imm _ _ _ (by exact live)]
  simp [Cpu.getReg, Regs.get_set_same, Value.writeView, Value.trunc, Size.mask, live, BitVec.add_assoc]
  intro r different
  exact Regs.get_set_ne _ _ _ _ (Ne.symm different)

theorem rejectReturn_effect (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + 360#64 + 48#64)) = true) :
    let t := run (rejectStatus ++ returnCode 360#64 7) s
    t.rip = s.mem.readSize .q (s.regs.get .rsp + 360#64 + 48#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rax = 5#64 ∧
    t.regs.get .rsp = s.regs.get .rsp + 416#64 ∧
    ∀ i : Fin 6, t.regs.get (savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + 360#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  let afterStatus := run rejectStatus s
  obtain ⟨_, mem, stopped, status, reg⟩ := rejectStatus_effect s live
  have sp : afterStatus.regs.get .rsp = s.regs.get .rsp := reg _ (by decide)
  have target : canonical (afterStatus.mem.readSize .q (afterStatus.regs.get .rsp + 360#64 + 48#64)) =
      true := by rw [sp, mem]; exact link
  change (run (rejectStatus ++ returnCode 360#64 7) s).rip = _ ∧ _
  rw [show run (rejectStatus ++ returnCode 360#64 7) s =
    run (returnCode 360#64 7) afterStatus by simp only [run, List.foldl_append, afterStatus]]
  have returned : run (returnCode 360#64 7) afterStatus = restoredState afterStatus 360#64 7 :=
    caller_leave_execution afterStatus 360#64 7 stopped target
  rw [returned]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link afterStatus 360#64 7
  refine ⟨pc.trans (by rw [sp, mem]), memory.trans mem, (restored_live _ _ _).trans stopped,
    (restored_status _ _ _).trans status, stack.trans (by rw [sp]; bv_omega), ?_⟩
  intro i
  rw [restored_register, sp, mem]

end Crypto.Ed25519.PointDecode.X86_64
