import Proofs.Ed25519PublicKey.X86CallerSHAEmit
import Proofs.SHA512Block.X86SeedFinalReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run restoredState
  restored_stack_and_link restored_register)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)

private def finalStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩

private theorem statusView (s : Cpu) (live : s.ms = none) :
    let u := step finalStatus s
    u.ms = none ∧ u.regs.get .rsp = s.regs.get .rsp ∧ u.mem = s.mem ∧ u.regs.get .rax = 0#64 := by
  simp (config := {decide := true}) [finalStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Regs.get_set_ne]

structure SHAFinalReturnMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 243#64
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true
  stack : ∀ j < 56, canonical (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHAStatusReturn_grants (s : Cpu) (auth : Authority) (frame : Val) (len : Nat)
    (live : s.ms = none)
    (linkCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp + frame + 48#64)) = true)
    (stackRead : ∀ j < 56, canonical (s.regs.get .rsp + frame + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + frame + BitVec.ofNat 64 j)) :
    observedDataGrants auth (finalStatus :: returnCode frame len) s ∧
      (run (finalStatus :: returnCode frame len) s).ms = none := by
  let status := step finalStatus s
  have control := statusView s live
  have released : (releaseFrame status frame len).regs.get .rsp = s.regs.get .rsp + frame := by
    simp only [releaseFrame, Regs.get_set_same, show status.regs.get .rsp = _ from control.2.1]
  have grants : observedDataGrants auth (finalStatus :: returnCode frame len) s := by
    change observedDataGrants auth (finalStatus :: returnCode frame len) s
    refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ?_⟩
    rw [show step _ status = _ from release_step status frame len control.1]
    apply popAccesses (s := releaseFrame status frame len) returnSlots control.1
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h;
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    rw [released]
    exact stackRead j fit
  have link : canonical (status.mem.readSize .q (status.regs.get .rsp + frame + 48#64)) = true := by
    rw [show status.mem = _ from control.2.2.1, show status.regs.get .rsp = _ from control.2.1]
    exact linkCanonical
  have ending : (run (finalStatus :: returnCode frame len) s).ms = none := by
    change (run (returnCode frame len) status).ms = none
    exact (congrArg Cpu.ms (return_run status frame len control.1 link)).trans
      ((restored_live status frame len).trans control.1)
  exact ⟨grants, ending⟩

set_option maxRecDepth 8192 in
theorem seedSHAFinalReturn_fromMemory {base auth s} (entry : SHAFinalReturnMemory base auth s) :
    FinalAccess base auth s finalRestoreCode := by
  have link : canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [BitVec.add_assoc]
    exact entry.link
  have control := seedSHAStatusReturn_grants s auth 8#64 4 entry.live link entry.stack
  exact fragmentPlacement_fromText (off := 243) (by decide +kernel) entry.pc entry.text entry.code control.1 control.2

structure SHAWrapperReturnMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 53#64
  text : loaded wrapperImage base s
  code : CodeAuthority wrapperImage base auth
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 264#64)) = true
  stack : ∀ j < 56, canonical (s.regs.get .rsp + 216#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 216#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHAWrapperReturn_fromMemory {base auth s} (entry : SHAWrapperReturnMemory base auth s) :
    WrapperAccess base auth s wrapperRestore := by
  have link : canonical (s.mem.readSize .q (s.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [BitVec.add_assoc]
    exact entry.link
  have control := seedSHAStatusReturn_grants s auth 216#64 7 entry.live link entry.stack
  exact fragmentPlacement_fromText (off := 53) (by decide +kernel) entry.pc entry.text entry.code control.1 control.2

theorem seedSHAFinalReturn_effect (s : Cpu) (live : s.ms = none)
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true) :
    let out := run finalRestoreCode s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp + 64#64 ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp + 56#64) ∧ out.ms = none := by
  dsimp only
  let status := step finalStatus s
  have control := statusView s live
  have link : canonical (status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [show status.mem = _ from control.2.2.1, show status.regs.get .rsp = _ from control.2.1, BitVec.add_assoc]
    exact canonicalLink
  have after := restored_stack_and_link status 8#64 4
  have shape : run finalRestoreCode s = run (returnCode 8#64 4) status := rfl
  rw [shape, return_run status 8#64 4 control.1 link]
  refine ⟨after.2.2.trans control.2.2.1, ?_, ?_, (restored_live status 8#64 4).trans control.1⟩
  · rw [after.1, show status.regs.get .rsp = _ from control.2.1]
    simp only [BitVec.add_assoc]
    rfl
  · rw [after.2.1, show status.mem = _ from control.2.2.1, show status.regs.get .rsp = _ from control.2.1,
      BitVec.add_assoc]
    rfl

structure SHAWrapperReturnView (s out : Cpu) : Prop where
  mem : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp + 272#64
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp + 264#64)
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) =
    s.mem.readSize .q (s.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem seedSHAWrapperReturn_effect (s : Cpu) (live : s.ms = none)
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp + 264#64)) = true) :
    SHAWrapperReturnView s (run wrapperRestore s) := by
  let status := step finalStatus s
  have control := statusView s live
  have link : canonical (status.mem.readSize .q (status.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [show status.mem = _ from control.2.2.1, show status.regs.get .rsp = _ from control.2.1, BitVec.add_assoc]
    exact canonicalLink
  have shape : run wrapperRestore s = run (returnCode 216#64 7) status := rfl
  rw [shape, return_run status 216#64 7 control.1 link]
  have restored := restored_stack_and_link status 216#64 7
  refine ⟨restored.2.2.trans control.2.2.1, ?_, ?_, (restored_live _ _ _).trans control.1, ?_⟩
  · rw [restored.1, show status.regs.get .rsp = _ from control.2.1]
    simp only [BitVec.add_assoc]
    rfl
  · rw [restored.2.1, show status.mem = _ from control.2.2.1, show status.regs.get .rsp = _ from control.2.1,
      BitVec.add_assoc]
    rfl
  · intro i
    rw [restored_register, show status.mem = _ from control.2.2.1, show status.regs.get .rsp = _ from control.2.1]

end Crypto.Ed25519.PublicKey.X86_64
