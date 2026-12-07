import Proofs.SHA512Blocks.X86OrdinaryFinalEntry
import Proofs.SHA512Blocks.X86OrdinaryDescriptorCount

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.X86_64 (byteView_read64 read64_write64)

theorem countSlots (sp : Val) (j : Fin 8) :
    let p := sp - 200#64 + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 336#64)).toNat ∧ 8 ≤ (p - (sp - 328#64)).toNat ∧
      696 ≤ (p - (sp - 1032#64)).toNat ∧ 64 ≤ (p - (sp - 264#64)).toNat ∧
      128 ≤ (p - (sp - 192#64)).toNat ∧
      8 ≤ (p - (sp - 272#64)).toNat ∧ 48 ≤ (p - (sp - 320#64)).toNat := by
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
theorem ordinaryGatedCount {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (noBlocks (updateEntry s)).mem.readSize .q (s.regs.get .rsp - 200#64) = ordinaryLength m := by
  let first := updateSaved (updateEntry s)
  have saved := ordinaryUpdateSave caller
  have zero : updateCountWord first = 0#64 := ordinarySavedCount caller
  have len : updateLengthWord first = ordinaryLength m := by
    rw [updateLengthWord, byteView_read64]
    exact (ordinaryUpdateEncoding caller).count
  have desc : (updateDescriptor (updateEntry s)).mem = first.mem.writeSize .q
      (first.regs.get .rdi + 64#64) (updateCountWord first + updateLengthWord first) :=
    updateDescriptorMemory _ saved.live
  rw [(ordinaryUpdateGate caller).memory, desc, zero, len, BitVec.zero_add, saved.context]
  rw [show s.regs.get .rsp - 264#64 + 64#64 = s.regs.get .rsp - 200#64 by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact read64_write64 _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ordinaryFinalCount {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let done := arbitraryFinalEntry s (ordinaryLength m)
    (finalSaved done).mem.readSize .q ((finalSaved done).regs.get .rdi + 64#64) = ordinaryLength m := by
  let u := updateEntry s
  let before := afterBlocks u
  let tail := tailCopyStart before
  let done := tailCopied before (tailLength m)
  let final := arbitraryFinalEntry s (ordinaryLength m)
  let site := arbitraryFinalSite s (ordinaryLength m)
  let updated := arbitraryUpdated s (ordinaryLength m)
  let p := s.regs.get .rsp - 200#64
  have dispatch := ordinaryFinalDispatch caller
  have update := ordinaryUpdateReturn caller
  have arg : updated = tailReturned before (tailLength m) :=
    congrArg (tailReturned before) (ordinaryTailLength caller)
  have updatedAlive : updated.ms = none := (congrArg Cpu.ms arg).trans update.live
  have live : final.ms = none := dispatch.live
  have first : finalSaved final = Crypto.Poly1305.X86_64.enteredCaller final 8#64 4 :=
    Crypto.Poly1305.X86_64.caller_enter_execution final 8#64 4 live
  have undo := Crypto.Poly1305.X86_64.entered_caller_state final 8#64 4
  have context : (finalSaved final).regs.get .rdi + 64#64 = p := by
    rw [first, undo.2.2.1, Regs.get_set_ne _ _ _ _ (by decide), show final.regs.get .rdi = _ from dispatch.context]
    simp only [p, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change (finalSaved final).mem.readSize .q ((finalSaved final).regs.get .rdi + 64#64) = _
  rw [context]
  refine Eq.trans ?_ (ordinaryGatedCount caller)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let q := p + BitVec.ofNat 64 j
  obtain ⟨linkGap, argGap, frameGap, stateGap, copyGap, finalGap, saveGap⟩ := countSlots (s.regs.get .rsp) ⟨j, fit⟩
  have save : (finalSaved final).mem.read q = final.mem.read q :=
    savedRead final live q (by rw [savedBase, show final.regs.get .rsp = _ from dispatch.stack, BitVec.sub_sub]; exact saveGap)
  have entered := call_operands site 443#64 dispatch.call.live dispatch.call.canonical
  have entrySlot : site.regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 :=
    entered.2.2.2.2.1.symm.trans dispatch.stack
  have call : final.mem.read q = site.mem.read q :=
    (congrArg (fun mem : Mem => mem.read q) entered.2.2.2.2.2).trans
      (store64_outside _ _ _ q ((congrArg (fun a => 8 ≤ (q - a).toNat) entrySlot).mpr finalGap))
  have args : site.mem = updated.mem := by
    show (run finalArgs updated).mem = updated.mem
    simp (config := {decide := true}) [finalArgs, step, Cpu.stopped, updatedAlive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have tailSetup := ordinaryTailSetup caller
  have copy := tailCopyPrefix_effect tail tailSetup.input (tailLength m) (Nat.le_refl _)
  have test := copyTest_effect (seedCopyPrefix tail (tailLength m)) copy.live (by rw [copy.pc]; exact tailSetup.input.exit)
  have tailArgs : tail.mem = before.mem := by
    show (run updateCopyArgsCode before).mem = before.mem
    have alive : before.ms = none := (ordinaryTailEntry caller).live
    simp (config := {decide := true}) [updateCopyArgsCode, step, Cpu.stopped, alive,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
      Value.writeView, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same]
  have throughTail : done.mem.read q = before.mem.read q :=
    (congrArg (fun mem : Mem => mem.read q) test.memory).trans
      ((copy.preserved q (by rw [tailSetup.destination]; exact (Nat.le_of_lt tailSetup.input.bounded).trans copyGap)).trans
        (congrArg (fun mem : Mem => mem.read q) tailArgs))
  have prefixKept : before.mem.read q = (noBlocks u).mem.read q := by
    by_cases zero : blockCount u = 0#64
    · change (afterBlocks u).mem.read q = _
      rw [afterBlocks, if_pos zero]
    · let core := compressorEntry u
      have desc := ordinaryBlockDispatch caller zero
      have sub := ordinaryBlockSubcall caller zero
      have frame : Crypto.Poly1305.X86_64.callerStack core 648#64 = s.regs.get .rsp - 1032#64 := by
        unfold Crypto.Poly1305.X86_64.callerStack
        rw [show core.regs.get .rsp = _ from desc.stack, BitVec.sub_sub, BitVec.sub_sub]
        rfl
      change (afterBlocks u).mem.read q = _
      rw [afterBlocks, if_neg zero]
      exact (sub.result.outside q (by rw [frame]; exact frameGap)
        (by rw [hashAddress, show core.regs.get .rdi = _ from desc.context]; exact stateGap)).trans
          (compressorKeepsGatedByte caller zero q linkGap argGap)
  exact save.trans (call.trans ((congrArg (fun mem : Mem => mem.read q) args).trans
    ((congrArg (fun t : Cpu => t.mem.read q) arg).trans
      ((congrArg (fun mem : Mem => mem.read q) update.memory).trans (throughTail.trans prefixKept)))))

end Crypto.SHA512Blocks.X86_64.Caller
