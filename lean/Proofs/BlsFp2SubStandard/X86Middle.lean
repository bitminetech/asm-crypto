import Proofs.BlsFp2SubStandard.X86Calls

namespace Crypto.BlsFp2SubStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.BlsFpSub.X86_64.Standard (Result)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Add.X86_64 (args withArguments args_effect remembered keepPointers upper_grants)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.X86_64 (savedReg)

set_option maxRecDepth 10000

theorem child_return {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool} {s t : Cpu}
    (ready : Ready c hi s) (result : Result (child_call ready) t) :
    t.rip = resume base hi ∧ t.regs.get .rsp = c.cpu.regs.get .rsp - 24#64 := by
  have ret := result.returns.trans ready.returnMatches
  have stack := result.stack
  change t.regs.get .rsp = Crypto.BlsFpSub.X86_64.Standard.stackAddr s + 8#64 at stack
  rw [ready.stack] at stack
  refine ⟨ret, stack.trans ?_⟩
  change c.cpu.regs.get .rsp - 32#64 + 8#64 = c.cpu.regs.get .rsp - 24#64
  bv_omega

theorem low_bases {sha : Bool} {base : Val} (c : Call sha base) (t : Cpu)
    (ready : Ready c false (invoked sha base false (entered c.cpu)))
    (result : Result (child_call ready) t) :
    t.regs.get .rbx = (left c.cpu).base ∧ t.regs.get .rbp = (right c.cpu).base ∧
      t.regs.get .r12 = (dst c.cpu).base := by
  have a := result.regs (0 : Fin 6)
  have b := result.regs (1 : Fin 6)
  have out := result.regs (2 : Fin 6)
  change t.regs.get .rbx = (invoked sha base false (entered c.cpu)).regs.get .rbx at a
  change t.regs.get .rbp = (invoked sha base false (entered c.cpu)).regs.get .rbp at b
  change t.regs.get .r12 = (invoked sha base false (entered c.cpu)).regs.get .r12 at out
  rw [branch_preserves_reg _ _ _ _ .rbx (by decide)] at a
  rw [branch_preserves_reg _ _ _ _ .rbp (by decide)] at b
  rw [branch_preserves_reg _ _ _ _ .r12 (by decide)] at out
  simpa (config := {decide := true}) [entered, spills, saveRegister, remembered, left, right, dst,
    Regs.get_set_ne, Regs.get_set_same] using And.intro a (And.intro b out)

theorem upper_position {sha : Bool} {base : Val} (c : Call sha base) (t : Cpu)
    (pc : t.rip = resume base false) (sp : t.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) (live : t.ms = none)
    (a : t.regs.get .rbx = (left c.cpu).base) (b : t.regs.get .rbp = (right c.cpu).base)
    (out : t.regs.get .r12 = (dst c.cpu).base) :
    Positioned c true (withArguments true t) := by
  refine ⟨?_, ?_, live, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [withArguments, pc, sp, a, b, out, lane, offset,
      Crypto.HMACSHA256.regionSlice, callOffset, resume, BitVec.add_assoc, Regs.get_set_same, Regs.get_set_ne]

theorem upper_segment {sha : Bool} {base : Val} (c : Call sha base) {t : Cpu} {prev : List Crypto.X86_64.Event}
    (prior : LinkedReplay (family sha base) (clipped c) c.cpu prev t)
    (pc : t.rip = resume base false) (live : t.ms = none) :
    ∃ trace, Replay (bytes sha) base (clipped c) t (args true) trace (withArguments true t) ∧
      LinkedReplay (family sha base) (clipped c) t trace (withArguments true t) := by
  have code := prior.keeps_code (loaded_authority c .wrapper) c.wrapperLoaded
  obtain ⟨trace, replay, linked⟩ := wrapper_segment (fragments sha).2.1 pc code (wrapper_authority c)
    (upper_grants _ t) (by rw [args_effect _ _ live]; exact live)
  rw [args_effect _ _ live] at replay linked
  exact ⟨trace, replay, linked⟩

end Crypto.BlsFp2SubStandard.X86_64
