import Proofs.BlsFp12Frobenius.X86Return
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state enteredCaller execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents run_save_registers restoreEvents returnCode
  restoreSlot popInstruction pop_step returnSlots releaseFrame release_step)
open Crypto.BlsFpMul.X86_64 (mov)

private def captureArgs : List Instr :=
  [mov .rbx .rsi, mov .rbp .rdi,
   ⟨.lea .q .r12 (relative (BitVec.ofInt 64 (x86PowersDelta - 27))), 7⟩,
   ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩]

private theorem observe_pushes (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observeOps (slots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩)) s =
      saveEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨reg, len⟩ := item
    have next : step ⟨.push .q (.reg reg), len⟩ s = saveRegister s (reg, len) := by
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Size.bytes]
    change (_, _, _) :: observeOps _ (step ⟨.push .q (.reg reg), len⟩ s) = _
    rw [next, ih (saveRegister s (reg, len)) (show (saveRegister s (reg, len)).ms = none from live)]
    simp only [saveRegister, saveEvents, Regs.get_set_same]
    rfl

private theorem observe_pops (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (fixed : ∀ item ∈ slots, item.1 ≠ .rsp) :
    observeOps (slots.map popInstruction ++ [⟨.ret, 1⟩]) s =
      restoreEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have kept := fixed item List.mem_cons_self
    have following := ih (restoreSlot s item) live (fun p h => fixed p (List.mem_cons_of_mem _ h))
    change (_, _, _) :: observeOps (rest.map popInstruction ++ [⟨.ret, 1⟩])
      (step (popInstruction item) s) = _
    rw [pop_step _ _ live, following]
    have same : (restoreSlot s item).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ kept, Regs.get_set_same]
    rw [same]
    obtain ⟨reg, len⟩ := item
    rfl

def captureEvents (pc sp : Val) : List Event :=
  saveEvents pc sp saveSlots ++
    [(pc + 10#64, ⟨.bin .sub .q (.reg .rsp) (.imm 104#64), 4⟩, [])] ++ pureEvents captureArgs (pc + 14#64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem capture_public (s : Cpu) (live : s.ms = none) :
    observeOps capture s = captureEvents s.rip (s.regs.get .rsp) := by
  have happy := (capture_effect s live).live
  change (execute (callerEnter 104#64 4 ++ captureArgs) s).ms = none at happy
  rw [execute_append, caller_enter_execution _ _ _ live] at happy
  have args := observe_pure captureArgs (enteredCaller s 104#64 4) happy (by decide +kernel) (by decide +kernel) (by
    intro i h k
    simp only [captureArgs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl)
  obtain ⟨_, argPC, _, _⟩ := entered_caller_state s 104#64 4
  change observeOps (callerEnter 104#64 4 ++ captureArgs) s = _
  rw [observe_append, caller_enter_execution _ _ _ live, args]
  have argPc : (enteredCaller s 104#64 4).rip = s.rip + 14#64 := argPC
  rw [argPc, callerEnter, observe_append, observe_pushes _ _ live, (show execute (saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩)) s = _ from run_save_registers _ _ live)]
  have pushPc : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  simp only [captureEvents, observeOps, pushPc]
  rfl

def leaveEvents (pc sp : Val) : List Event :=
  (pc, ⟨.bin .add .q (.reg .rsp) (.imm 104#64), 4⟩, []) ::
    restoreEvents (pc + 4#64) (sp + 104#64) returnSlots

theorem leave_public (s : Cpu) (live : s.ms = none) :
    observeOps Fragment.leave.ops s = leaveEvents s.rip (s.regs.get .rsp) := by
  have fixed (item : GPR × Nat) (member : item ∈ returnSlots) : item.1 ≠ .rsp := by
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst item <;> decide
  have following := observe_pops returnSlots (releaseFrame s 104#64 4) live fixed
  change (_, _, _) :: observeOps (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 104#64), 4⟩ s) = _
  rw [release_step _ _ _ live, following]
  simp only [releaseFrame, Regs.get_set_same]
  rfl

end Crypto.BlsFp12Frobenius.X86_64
