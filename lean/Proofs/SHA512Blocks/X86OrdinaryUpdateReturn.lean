import Proofs.SHA512Blocks.X86OrdinaryBlockInput
import Proofs.SHA512Blocks.X86OrdinaryTailLoop
import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase returnCode returnSlots return_run restoredState restored_stack_and_link restored_live restored_status releaseFrame release_step)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants popAccesses)

def zeroStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩

theorem statusView (s : Cpu) (live : s.ms = none) :
    let u := step zeroStatus s
    u.ms = none ∧ u.regs.get .rsp = s.regs.get .rsp ∧ u.mem = s.mem ∧ u.regs.get .rax = 0#64 := by
  simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Regs.get_set_ne]

set_option maxRecDepth 8192 in
theorem zeroStatusReturnGrants (s : Cpu) (auth : Authority) (frame : Val) (len : Nat)
    (live : s.ms = none)
    (linkCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp + frame + 48#64)) = true)
    (stackRead : ∀ j < 56, canonical (s.regs.get .rsp + frame + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + frame + BitVec.ofNat 64 j)) :
    observedDataGrants auth (zeroStatus :: returnCode frame len) s ∧
      (run (zeroStatus :: returnCode frame len) s).ms = none := by
  let status := step zeroStatus s
  have control := statusView s live
  have released : (releaseFrame status frame len).regs.get .rsp = s.regs.get .rsp + frame := by
    simp only [releaseFrame, Regs.get_set_same, show status.regs.get .rsp = _ from control.2.1]
  have grants : observedDataGrants auth (zeroStatus :: returnCode frame len) s := by
    change observedDataGrants auth (zeroStatus :: returnCode frame len) s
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
  have ending : (run (zeroStatus :: returnCode frame len) s).ms = none := by
    change (run (returnCode frame len) status).ms = none
    exact (congrArg Cpu.ms (return_run status frame len control.1 link)).trans
      ((restored_live status frame len).trans control.1)
  exact ⟨grants, ending⟩

private theorem linkSlots (sp : Val) (j : Fin 8) :
    let p := sp - 272#64 + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 336#64)).toNat ∧ 8 ≤ (p - (sp - 328#64)).toNat ∧
      48 ≤ (p - (sp - 320#64)).toNat ∧ 8 ≤ (p - (sp - 264#64 + 64#64)).toNat ∧
      696 ≤ (p - (sp - 1032#64)).toNat ∧ 64 ≤ (p - (sp - 264#64)).toNat ∧
      128 ≤ (p - (sp - 192#64)).toNat := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ordinaryUpdateClosedLink {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let done := tailCopied (afterBlocks (updateEntry s)) (tailLength m)
    done.mem.readSize .q (done.regs.get .rsp + 56#64) = base + 42#64 := by
  let entry := updateEntry s
  let before := afterBlocks entry
  let start := tailCopyStart before
  let n := tailLength m
  let done := tailCopied before n
  have setup := ordinaryTailSetup caller
  have front := ordinaryUpdateEntry caller
  have copy := tailCopyPrefix_effect start setup.input n (Nat.le_refl _)
  have tail := copyTest_effect (seedCopyPrefix start n) copy.live (by rw [copy.pc]; exact setup.input.exit)
  have current : done.regs.get .rsp = s.regs.get .rsp - 328#64 :=
    (congrArg (·.get .rsp) tail.registers).trans (copy.stack.trans setup.stack)
  have link : done.regs.get .rsp + 56#64 = s.regs.get .rsp - 272#64 := by
    rw [current]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have initial : entry.mem.readSize .q (s.regs.get .rsp - 272#64) = base + 42#64 := by
    calc
      _ = entry.mem.readSize .q (entry.regs.get .rsp) := congrArg (fun p => entry.mem.readSize .q p) front.stack.symm
      _ = (updateSite s).rip + 5#64 := front.target.returnWord
      _ = _ := by rw [front.call.site, BitVec.add_assoc]; rfl
  change done.mem.readSize .q (done.regs.get .rsp + 56#64) = _
  rw [link]
  refine Eq.trans ?_ initial
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j
  obtain ⟨callGap, argsGap, saveGap, countGap, frameGap, stateGap, copyGap⟩ := linkSlots (s.regs.get .rsp) ⟨j, fit⟩
  have prefixKeeps : done.mem.read p = start.mem.read p :=
    (congrArg (fun mem : Mem => mem.read p) tail.memory).trans
      (copy.preserved p (by rw [setup.destination]; exact (Nat.le_of_lt setup.input.bounded).trans copyGap))
  have noArgsWrite : start.mem = before.mem := by
    show (run updateCopyArgsCode before).mem = before.mem
    have alive : before.ms = none := (ordinaryTailEntry caller).live
    simp (config := {decide := true}) [updateCopyArgsCode, step, Cpu.stopped, alive, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
      Cpu.setFlags, Value.writeView, Value.trunc_q, Ea.addr, Ea.offset,
      Regs.get_set_ne, Regs.get_set_same]
  have keptSaved : before.mem.read p = (updateSaved entry).mem.read p := by
    by_cases empty : blockCount entry = 0#64
    · change (afterBlocks entry).mem.read p = _
      rw [afterBlocks, if_pos empty]
      exact (congrArg (fun mem : Mem => mem.read p) (ordinaryUpdateGate caller).memory).trans
        (descriptorKeepsByte caller p countGap)
    · let core := compressorEntry entry
      have stage := ordinaryBlockDispatch caller empty
      have result := (ordinaryBlockSubcall caller empty).result
      have frame : Crypto.Poly1305.X86_64.callerStack core 648#64 = s.regs.get .rsp - 1032#64 := by
        unfold Crypto.Poly1305.X86_64.callerStack
        rw [show core.regs.get .rsp = _ from stage.stack, BitVec.sub_sub, BitVec.sub_sub]
        rfl
      change (afterBlocks entry).mem.read p = _
      rw [afterBlocks, if_neg empty]
      exact (result.outside p (by rw [frame]; exact frameGap)
        (by rw [hashAddress, show core.regs.get .rdi = _ from stage.context]; exact stateGap)).trans
          (compressorKeepsSavedByte caller empty p callGap argsGap countGap)
  have savedKeeps : (updateSaved entry).mem.read p = entry.mem.read p := by
    apply savedRead entry front.target.live
    rw [savedBase, show entry.regs.get .rsp = _ from front.stack, BitVec.sub_sub]
    exact saveGap
  exact prefixKeeps.trans ((congrArg (fun mem : Mem => mem.read p) noArgsWrite).trans (keptSaved.trans savedKeeps))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ordinaryUpdatePlacement {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let before := afterBlocks (updateEntry s)
    RepairedUpdateAccess (base + 176#64) (logicalAuthority base s m extent) (tailCopied before (tailLength m)) updateRestoreCode := by
  let before := afterBlocks (updateEntry s)
  let start := tailCopyStart before
  let done := tailCopied before (tailLength m)
  let rights := logicalAuthority base s m extent
  have setup := ordinaryTailSetup caller
  have loop := ordinaryTailLoop caller
  have copy := tailCopyPrefix_effect start setup.input (tailLength m) (Nat.le_refl _)
  have tested := copyTest_effect (seedCopyPrefix start (tailLength m)) copy.live (by rw [copy.pc]; exact setup.input.exit)
  have stack : done.regs.get .rsp = s.regs.get .rsp - 328#64 :=
    (congrArg (·.get .rsp) tested.registers).trans (copy.stack.trans setup.stack)
  have grants (j : Nat) (fit : j < 56) : canonical (done.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (done.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) := by
    have offset : done.regs.get .rsp + 8#64 = (callMemory base s extent).frame.base + 712#64 := by
      rw [stack, callerFrameAddress s 328 (by decide), BitVec.add_assoc]
      rfl
    rw [offset, BitVec.add_assoc, ← show BitVec.ofNat 64 712 = 712#64 from rfl, ← BitVec.ofNat_add]
    have atFrame := caller_region_contains_offset _ caller.memory.frameValid (712 + j) (by change 712 + j < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr atFrame)), .inl (.inr (.inr (.inl atFrame)))⟩
  have canonicalLink : canonical (done.mem.readSize .q (done.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [BitVec.add_assoc]
    change canonical (done.mem.readSize .q (done.regs.get .rsp + 56#64)) = true
    rw [ordinaryUpdateClosedLink caller]
    simpa only [BitVec.add_zero] using ((codeAuthority caller Crypto.SHA512CallerRebindImage.X86_64.entry 0 (by decide +kernel)).code 42 (by decide +kernel)).1
  have restore := zeroStatusReturnGrants done rights 8#64 4 loop.live canonicalLink grants
  exact fragmentPlacement_fromText (show checkedFragment seedDecode update 211 updateRestoreCode = true by decide +kernel)
    loop.pc loop.text (codeAuthority caller update 176 (by decide +kernel)) restore.1 restore.2

theorem ordinaryUpdate_replays {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    RepairedUpdate (base + 176#64) (logicalAuthority base s m extent) (updateEntry s) (tailLength m) := by
  have save := ordinaryUpdateSave caller
  have desc := ordinaryUpdateDescriptor caller
  have gate := ordinaryUpdateGate caller
  have front := (MachineSeedPath.fragment save.admission).trans ((MachineSeedPath.fragment desc.admission).trans
    ((MachineSeedPath.fragment gate.refill).trans (MachineSeedPath.fragment gate.gate)))
  have close := (ordinaryTailLoop caller).path.trans (MachineSeedPath.fragment (ordinaryUpdatePlacement caller))
  refine ⟨front, ?_, close⟩
  intro positive
  have dispatch := ordinaryBlockDispatch caller positive
  have memory := ordinaryBlockSubcall caller positive
  obtain ⟨args, branch⟩ := fullReplay (base + 176#64) _ _ dispatch.args dispatch.call
  have blockFront := (MachineSeedPath.fragment dispatch.buffers).trans args
  obtain ⟨ops, ev, replay, _, _⟩ := memory.publicTrace memory ⟨by constructor <;> rfl, rfl⟩ rfl
  exact ⟨blockFront, branch, ⟨ops, ev, replay⟩⟩

structure OrdinaryUpdateReturn (base : Val) (s : Cpu) (m : ByteList) : Prop where
  pc : (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).rip = base + 42#64
  stack : (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).regs.get .rsp = s.regs.get .rsp - 264#64
  live : (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).ms = none
  status : (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).regs.get .rax = 0#64
  memory : (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).mem =
    (tailCopied (afterBlocks (updateEntry s)) (tailLength m)).mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ordinaryUpdateReturn {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryUpdateReturn base s m := by
  let before := afterBlocks (updateEntry s)
  let start := tailCopyStart before
  let done := tailCopied before (tailLength m)
  let status := step zeroStatus done
  let out := tailReturned before (tailLength m)
  have setup := ordinaryTailSetup caller
  have loop := ordinaryTailLoop caller
  have copy := tailCopyPrefix_effect start setup.input (tailLength m) (Nat.le_refl _)
  have tested := copyTest_effect (seedCopyPrefix start (tailLength m)) copy.live (by rw [copy.pc]; exact setup.input.exit)
  have rsp : done.regs.get .rsp = s.regs.get .rsp - 328#64 :=
    (congrArg (·.get .rsp) tested.registers).trans (copy.stack.trans setup.stack)
  have effect := statusView done loop.live
  have link : status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64) = base + 42#64 := by
    rw [show status.mem = _ from effect.2.2.1, show status.regs.get .rsp = _ from effect.2.1, BitVec.add_assoc]
    exact ordinaryUpdateClosedLink caller
  have readable : canonical (status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [link]
    simpa only [BitVec.add_zero] using
      ((codeAuthority caller Crypto.SHA512CallerRebindImage.X86_64.entry 0 (by decide +kernel)).code 42 (by decide +kernel)).1
  have executed : out = restoredState status 8#64 4 := return_run status 8#64 4 effect.1 readable
  have restored := restored_stack_and_link status 8#64 4
  refine ⟨(congrArg Cpu.rip executed).trans (restored.2.1.trans link), ?_,
    (congrArg Cpu.ms executed).trans ((restored_live _ _ _).trans effect.1),
    (congrArg (fun t : Cpu => t.regs.get .rax) executed).trans ((restored_status _ _ _).trans effect.2.2.2),
    (congrArg Cpu.mem executed).trans (restored.2.2.trans effect.2.2.1)⟩
  change out.regs.get .rsp = _
  rw [executed, restored.1, show status.regs.get .rsp = _ from effect.2.1, rsp]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Crypto.SHA512Blocks.X86_64.Caller
