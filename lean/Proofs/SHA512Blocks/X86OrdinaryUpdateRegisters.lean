import Proofs.SHA512Blocks.X86OrdinaryUpdateReturn

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase returnCode return_run restoredState restored_register frame_saved_memory frame_saved_word)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)

private theorem savedSlots (sp : Val) (j : Fin 56) :
    let p := sp - 320#64 + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 336#64)).toNat ∧ 8 ≤ (p - (sp - 328#64)).toNat ∧
      8 ≤ (p - (sp - 264#64 + 64#64)).toNat ∧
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
theorem ordinaryUpdateRetainedSlot {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Fin 7) :
    let done := tailCopied (afterBlocks (updateEntry s)) (tailLength m)
    let p := s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (8 * j.val)
    done.mem.readSize .q p = (updateSaved (updateEntry s)).mem.readSize .q p := by
  let entry := updateEntry s
  let before := afterBlocks entry
  let start := tailCopyStart before
  let n := tailLength m
  let done := tailCopied before n
  have setup := ordinaryTailSetup caller
  have copy := tailCopyPrefix_effect start setup.input n (Nat.le_refl _)
  have tail := copyTest_effect (seedCopyPrefix start n) copy.live (by rw [copy.pc]; exact setup.input.exit)
  let address := s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (8 * j.val)
  change done.mem.readSize .q address = (updateSaved entry).mem.readSize .q address
  apply Mem.readN_congr _ _ _ 8
  intro k used
  let p := s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (8 * j.val + k)
  rw [show address + BitVec.ofNat 64 k = p by unfold address p; rw [BitVec.add_assoc, BitVec.ofNat_add]]
  have fits : 8 * j.val + k < 56 := by have := j.isLt; omega
  obtain ⟨callGap, argsGap, countGap, frameGap, stateGap, copyGap⟩ := savedSlots (s.regs.get .rsp) ⟨8 * j.val + k, fits⟩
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
  exact prefixKeeps.trans ((congrArg (fun mem : Mem => mem.read p) noArgsWrite).trans keptSaved)

set_option maxRecDepth 8192 in
theorem ordinaryUpdatePreservesRegs {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 6) :
    (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).regs.get (savedReg i) =
      (updateEntry s).regs.get (savedReg i) := by
  let entry := updateEntry s
  let before := afterBlocks entry
  let start := tailCopyStart before
  let done := tailCopied before (tailLength m)
  let status := step zeroStatus done
  let out := tailReturned before (tailLength m)
  let slot : Fin 7 := ⟨5 - i.val, by omega⟩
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
  have restore := restored_register status 8#64 4 i
  have atSlot : status.regs.get .rsp + 8#64 = s.regs.get .rsp - 320#64 := by
    rw [show status.regs.get .rsp = _ from effect.2.1, rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change out.regs.get (savedReg i) = _
  rw [executed, restore, show status.mem = _ from effect.2.2.1, atSlot, ordinaryUpdateRetainedSlot caller slot]
  have front := ordinaryUpdateEntry caller
  have saved : updateSaved entry = _ := caller_enter_execution entry 8#64 4 front.target.live
  have address : savedBase entry = s.regs.get .rsp - 320#64 := by
    rw [savedBase, show entry.regs.get .rsp = _ from front.stack, BitVec.sub_sub]
    rfl
  rw [← address, saved, (entered_caller_state entry 8#64 4).2.2.2, ← frame_saved_memory .entry entry]
  exact frame_saved_word .entry entry i

end Crypto.SHA512Blocks.X86_64.Caller
