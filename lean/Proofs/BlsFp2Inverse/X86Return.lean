import Proofs.BlsFp2Inverse.X86WrapperPublic
import Proofs.BlsFp2Inverse.X86Stage
import X86.Effects

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations caller_return_public)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register
  restored_status restored_live)
open Crypto.Poly1305.X86_64 (caller_leave_execution DataGrants)

def cleared (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rax 0#64
    rip := s.rip + 2#64
    flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}}

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = cleared s := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [cleared, Value.trunc, Value.writeView, Size.mask]

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : observations leave s = observations leave t := by
  have atPC : (cleared s).rip = (cleared t).rip := by simp only [cleared, pc]
  have atSP : (cleared s).regs.get .rsp = (cleared t).regs.get .rsp := by
    simp (config := {decide := true}) only [cleared, Regs.get_set_ne, sp]
  have tail := caller_return_public 104#64 4 atPC atSP (show (cleared s).ms = none from ls)
    (show (cleared t).ms = none from lt)
  change (s.rip, _, []) :: observations (returnCode 104#64 4)
      (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) =
    (t.rip, _, []) :: observations (returnCode 104#64 4)
      (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ t)
  rw [clear_effect _ ls, clear_effect _ lt, pc, tail]

structure ReturnWords (initial now : Cpu) : Prop where
  link : now.mem.readSize .q (initial.regs.get .rsp) = initial.mem.readSize .q (initial.regs.get .rsp)
  saved : ∀ i : Fin 6,
    now.mem.readSize .q (initial.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      initial.regs.get (savedReg i)

structure Returned (initial body out : Cpu) : Prop where
  result : out.regs.get .rax = 0#64
  rsp : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  link : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  memory : out.mem = body.mem
  live : out.ms = none

theorem return_run {base : Val} {c : Invocation fast base} {s : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (words : ReturnWords c.cpu s) :
    Returned c.cpu s (execute leave s) := by
  have sp : (cleared s).regs.get .rsp = c.cpu.regs.get .rsp - 152#64 := by
    simpa (config := {decide := true}) only [cleared, Regs.get_set_ne] using ptrs.work
  have returnCell : (cleared s).regs.get .rsp + 104#64 + 48#64 = c.cpu.regs.get .rsp := by rw [sp]; bv_omega
  have canonicalReturn : canonical ((cleared s).mem.readSize .q ((cleared s).regs.get .rsp + 104#64 + 48#64)) = true := by
    rw [returnCell]
    change canonical (s.mem.readSize .q (c.cpu.regs.get .rsp)) = true
    rw [words.link]
    exact c.canonicalReturn
  have executing : execute leave s = restoredState (cleared s) 104#64 4 := by
    change execute (returnCode 104#64 4) (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) = _
    rw [clear_effect s live, caller_leave_execution _ _ _ (show (cleared s).ms = none from live)]
    simpa only [BitVec.add_assoc] using canonicalReturn
  obtain ⟨restoredSP, link, mem⟩ := restored_stack_and_link (cleared s) 104#64 4
  rw [executing]
  refine ⟨?_, ?_, ?_, ?_, mem, ?_⟩
  · rw [restored_status]
    simp only [cleared, Regs.get_set_same]
  · rw [restoredSP, sp]
    bv_omega
  · rw [link, returnCell]
    exact words.link
  · intro i
    rw [restored_register, sp]
    have addr : c.cpu.regs.get .rsp - 152#64 + 104#64 = c.cpu.regs.get .rsp - 48#64 := by bv_omega
    rw [addr]
    exact words.saved i
  · exact (restored_live _ _ _).trans live

end Crypto.BlsFp2Inverse.X86_64
