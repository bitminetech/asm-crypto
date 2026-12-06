import Proofs.Ed25519PublicKey.X86CallerSHAUpdate

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (returnCode return_run restoredState restored_live restored_stack_and_link
  restored_register frame_saved_memory frame_saved_word savedBase savedOffset)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack)
open Crypto.X86_64 (savedReg)

private theorem ctxDelta (sp a b : Val) : sp + a - (sp + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    sp + a = a + sp := BitVec.add_comm _ _
    _ = ((a - b) + b) + sp := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

structure SeedUpdateReturnedView (s : Cpu) (link : Val) : Prop where
  live : (updateReturned s).ms = none
  pc : (updateReturned s).rip = link
  sp : (updateReturned s).regs.get .rsp = s.regs.get .rsp + 8#64
  memory : (updateReturned s).mem = (updateCopied s).mem
  saved : ∀ i : Fin 6, (updateReturned s).regs.get (savedReg i) = s.regs.get (savedReg i)

private theorem copied_eq (s : Cpu) : updateCopied s = copyTested (seedCopyPrefix (updateCopyStart s) 32) := rfl

private def updateStatus (s : Cpu) := step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ (updateCopied s)

attribute [local irreducible] seedCopyPrefix updateCopied updateCopyStart

private theorem restoreCode_execute (s : Cpu) :
    run updateRestoreCode s = run (returnCode 8#64 4) (step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s) := rfl

private theorem updateReturn_execute (s : Cpu) :
    updateReturned s = run (returnCode 8#64 4) (updateStatus s) :=
  restoreCode_execute (updateCopied s)

set_option maxRecDepth 8192 in
private theorem updateStatus_view (s : Cpu) (data : SeedUpdateData s) :
    (updateStatus s).ms = none ∧ (updateStatus s).regs.get .rsp = (updateCopied s).regs.get .rsp ∧
      (updateStatus s).mem = (updateCopied s).mem := by
  have plan := seedUpdate_control s data
  have copiedView := seedCopyPrefix_effect (updateCopyStart s) plan.copyInput 32 (by decide)
  have last := copyTest_effect (seedCopyPrefix (updateCopyStart s) 32) copiedView.live
    (by rw [copiedView.pc]; exact plan.copyInput.exit)
  have live : (updateCopied s).ms = none := (congrArg Cpu.ms (copied_eq s)).trans last.live
  simp (config := {decide := true}) [updateStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Value.writeView, Regs.get_set_ne]

set_option maxRecDepth 8192 in
private theorem updateReturn_result (s : Cpu) (data : SeedUpdateData s) (link : Val)
    (canonicalLink : canonical link = true)
    (word : (updateCopied s).mem.readSize .q ((updateCopied s).regs.get .rsp + 56#64) = link) :
    updateReturned s = restoredState (updateStatus s) 8#64 4 := by
  let status := updateStatus s
  have statusView := updateStatus_view s data
  have linkWord : status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64) = link := by
    rw [show status.mem = _ from statusView.2.2, show status.regs.get .rsp = _ from statusView.2.1, BitVec.add_assoc]
    exact word
  exact (updateReturn_execute s).trans (return_run status 8#64 4 statusView.1 (by rw [linkWord]; exact canonicalLink))

set_option maxRecDepth 8192 in
private theorem updateRestored_saved {base auth s} (data : SeedUpdateData s) (front : SHAUpdateCopyFront base auth s)
    (ctx : s.regs.get .rdi = s.regs.get .rsp + 8#64) (result : updateReturned s = restoredState (updateStatus s) 8#64 4) :
    ∀ i : Fin 6, (updateReturned s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  let copied := updateCopied s
  let status := updateStatus s
  have plan := seedUpdate_control s data
  have statusView := updateStatus_view s data
  intro i
  let off := savedOffset i
  have slot : status.regs.get .rsp + 8#64 + BitVec.ofNat 64 off = savedBase s + BitVec.ofNat 64 off := by
    rw [statusView.2.1, show copied.regs.get .rsp = _ from plan.restoreStack, callerStack,
      BitVec.sub_add_cancel, savedBase]
  have push : (updateSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 off) = s.regs.get (savedReg i) := by
    have save := caller_enter_execution s 8#64 4 data.live
    rw [show updateSaved s = _ from save, (entered_caller_state s 8#64 4).2.2.2, ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  have recovered : copied.mem.readSize .q (savedBase s + BitVec.ofNat 64 off) =
      (updateSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro j fit
    let p := savedBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 j
    have ptr : p = s.regs.get .rsp + (-48#64 + (BitVec.ofNat 64 off + BitVec.ofNat 64 j)) := by
      change s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j = _
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have gap (width disp : Nat) (h : ∀ (k : Fin 6) (l : Fin 8), width ≤
        (-48#64 + (BitVec.ofNat 64 (savedOffset k) + BitVec.ofNat 64 l.val) -
          (8#64 + BitVec.ofNat 64 disp)).toNat) :
        width ≤ (p - (s.regs.get .rdi + BitVec.ofNat 64 disp)).toNat := by
      rw [ptr, ctx, BitVec.add_assoc, ctxDelta]
      exact h i ⟨j, fit⟩
    exact updateCopied_keepsSave data front p
      (gap 8 64 (by decide +kernel)) (gap 32 72 (by decide +kernel))
  rw [show (updateReturned s).regs.get (savedReg i) = _ from
    (congrArg (fun u : Cpu => u.regs.get (savedReg i)) result).trans (restored_register status 8#64 4 i),
    statusView.2.2, show status.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)) = _ from slot]
  exact recovered.trans push


set_option maxRecDepth 8192 in
theorem seedUpdate_returnedView {base auth s link} (data : SeedUpdateData s) (front : SHAUpdateCopyFront base auth s)
    (ctx : s.regs.get .rdi = s.regs.get .rsp + 8#64) (canonicalLink : canonical link = true)
    (word : (updateCopied s).mem.readSize .q ((updateCopied s).regs.get .rsp + 56#64) = link) :
    SeedUpdateReturnedView s link := by
  let copied := updateCopied s
  let status := updateStatus s
  have plan := seedUpdate_control s data
  have statusView := updateStatus_view s data
  have result := updateReturn_result s data link canonicalLink word
  have address : status.regs.get .rsp + 8#64 + 48#64 = copied.regs.get .rsp + 56#64 := by
    rw [statusView.2.1, BitVec.add_assoc]
    rfl
  have linkWord : status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64) = link := by
    rw [statusView.2.2, address]
    exact word
  have after := restored_stack_and_link status 8#64 4
  have stack : (updateReturned s).regs.get .rsp = s.regs.get .rsp + 8#64 := by
    rw [show (updateReturned s).regs.get .rsp = _ from (congrArg (fun u : Cpu => u.regs.get .rsp) result).trans after.1,
      statusView.2.1, show copied.regs.get .rsp = _ from plan.restoreStack, callerStack,
      BitVec.sub_add_cancel, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨(congrArg Cpu.ms result).trans ((restored_live status 8#64 4).trans statusView.1),
    (congrArg Cpu.rip result).trans (after.2.1.trans linkWord), stack,
    (congrArg Cpu.mem result).trans (after.2.2.trans statusView.2.2), updateRestored_saved data front ctx result⟩
end Crypto.Ed25519.PublicKey.X86_64
