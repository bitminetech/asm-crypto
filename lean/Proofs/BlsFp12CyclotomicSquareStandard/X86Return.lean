import Proofs.BlsFp12CyclotomicSquareStandard.X86Context
import Proofs.BlsFp2Inverse.X86Return

namespace Crypto.BlsFp12CyclotomicSquareStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations caller_return_public)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register
  restored_status restored_live)
open Crypto.Poly1305.X86_64 (caller_leave_execution)

open Crypto.BlsFp2Inverse.X86_64 (cleared clear_effect ReturnWords Returned)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.P256.ModAdd.X86_64 (fragment_replay DataGrants)

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : observations leave s = observations leave t := by
  have atPC : (cleared s).rip = (cleared t).rip := by simp only [cleared, pc]
  have atSP : (cleared s).regs.get .rsp = (cleared t).regs.get .rsp := by
    simp (config := {decide := true}) only [cleared, Regs.get_set_ne, sp]
  have tail := caller_return_public 488#64 7 atPC atSP (show (cleared s).ms = none from ls)
    (show (cleared t).ms = none from lt)
  change (s.rip, _, []) :: observations (returnCode 488#64 7)
      (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) =
    (t.rip, _, []) :: observations (returnCode 488#64 7)
      (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ t)
  rw [clear_effect _ ls, clear_effect _ lt, pc, tail]

theorem return_run {base : Val} {c : Invocation base} {s : Cpu}
    (ptrs : Pointers c.cpu s) (live : s.ms = none) (words : ReturnWords c.cpu s) :
    Returned c.cpu s (execute leave s) := by
  have sp : (cleared s).regs.get .rsp = c.cpu.regs.get .rsp - 536#64 := by
    simpa (config := {decide := true}) only [cleared, Regs.get_set_ne] using ptrs.work
  have returnCell : (cleared s).regs.get .rsp + 488#64 + 48#64 = c.cpu.regs.get .rsp := by rw [sp]; bv_omega
  have canonicalReturn : canonical ((cleared s).mem.readSize .q ((cleared s).regs.get .rsp + 488#64 + 48#64)) = true := by
    rw [returnCell]
    change canonical (s.mem.readSize .q (c.cpu.regs.get .rsp)) = true
    rw [words.link]
    exact c.returnCanonical
  have executing : execute leave s = restoredState (cleared s) 488#64 7 := by
    change execute (returnCode 488#64 7) (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) = _
    rw [clear_effect s live, caller_leave_execution _ _ _ (show (cleared s).ms = none from live)]
    simpa only [BitVec.add_assoc] using canonicalReturn
  obtain ⟨restoredSP, link, mem⟩ := restored_stack_and_link (cleared s) 488#64 7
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
    have addr : c.cpu.regs.get .rsp - 536#64 + 488#64 = c.cpu.regs.get .rsp - 48#64 := by bv_omega
    rw [addr]
    exact words.saved i
  · exact (restored_live _ _ _).trans live

theorem leave_replay {base : Val} (c : Invocation base) {s : Cpu}
    (ptrs : Pointers c.cpu s) (live : s.ms = none) (words : ReturnWords c.cpu s)
    (pc : s.rip = c.cpu.rip + 1111#64) (ctx : Context c.cpu s) :
    ∃ events, Replay decoder selectedInstructions c.cpu.rip c.authority s leave events (execute leave s) := by
  have sp : (cleared s).regs.get .rsp = (layout c.cpu).workBase := by
    simpa (config := {decide := true}) only [cleared, Regs.get_set_ne] using ptrs.work
  have grants : DataGrants c.authority leave s := by
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [clear_effect s live]
    exact leave_grants c (show (cleared s).ms = none from live) sp
  obtain ⟨events, path⟩ := fragment_replay fragments.2.2 pc (ctx.mapped .wrapper)
    (c.codeRights .wrapper) grants (return_run ptrs live words).live
  exact ⟨events, wrapper_replay path (by decide +kernel)⟩

end Crypto.BlsFp12CyclotomicSquareStandard.X86_64
