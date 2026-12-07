import Proofs.SHA512Blocks.X86OrdinaryUpdateSave
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside savedBase store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells writeWords_word)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state)
open Crypto.SHA512Block.X86_64 (updateSaved updateArgs)
open Crypto.SHA512OneShot (frameOffset)

theorem updateArgsMemory (s : Cpu) (live : s.ms = none) : (run updateArgs s).mem = s.mem := by
  simp (config := {decide := true}) [updateArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]

theorem savedRead (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 48 ≤ (p - savedBase s).toNat) :
    (updateSaved s).mem.read p = s.mem.read p := by
  have reached : updateSaved s = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 live
  rw [reached, (entered_caller_state s 8#64 4).2.2.2, ← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p outside

theorem updateSlot {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (updateSite s).regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := by
  have ready := (ordinaryUpdateEntry call).target.stack
  have known := (ordinaryUpdateEntry call).stack
  exact ready.symm.trans known

set_option maxRecDepth 8192 in
theorem ordinaryUpdateSavedOutside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val) (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
    (updateSaved (updateEntry s)).mem.read p = s.mem.read p := by
  let root := s.regs.get .rsp - 1032#64
  have away (n width : Nat) (fit : n ≤ 1032) (widthFits : width ≤ n) :
      width ≤ (p - (s.regs.get .rsp - BitVec.ofNat 64 n)).toNat := by
    rw [callerFrameAddress s n fit]
    exact frameOffset p root (1032 - n) 1032 width (by omega) (by omega) outside
  have entry := ordinaryUpdateEntry call
  have init := callerInitialized call
  have initSite := initSite_view (callerInitMemory call)
  have place := callerInitPlacement call
  have initSlot : (Caller.initSite s).regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := by
    rw [initSite.sp, BitVec.sub_sub]; rfl
  have step1 : (updateSaved (updateEntry s)).mem.read p = (updateEntry s).mem.read p := by
    apply savedRead _ entry.target.live
    rw [savedBase, entry.stack, BitVec.sub_sub, show (272#64 + 48#64 : Val) = 320#64 from rfl]
    exact away 320 48 (by decide) (by decide)
  have entered : (updateEntry s).mem = (updateSite s).mem.writeSize .q
      ((updateSite s).regs.get .rsp - 8#64) ((updateSite s).rip + 5#64) :=
    (call_operands _ _ entry.call.live entry.call.canonical).2.2.2.2.2
  have step2 := (congrArg (fun m : Mem => m.read p) entered).trans
    (store64_outside _ _ _ p ((congrArg (fun q => 8 ≤ (p - q).toNat) (updateSlot call)).mpr (away 272 8 (by decide) (by decide))))
  have step3 := congrArg (fun m : Mem => m.read p) (updateArgsMemory (initialized s) init.live)
  have step4 : (initialized s).mem.read p = (initEntry s).mem.read p := by
    rw [← byteView_read, ← byteView_read (initEntry s).mem, init.memory]
    exact read8_of_cell _ (writeWords_outside _ _ _ 9 p (away 264 72 (by decide) (by decide)))
  have launched : (initEntry s).mem = (Caller.initSite s).mem.writeSize .q
      ((Caller.initSite s).regs.get .rsp - 8#64) ((Caller.initSite s).rip + 5#64) :=
    (call_operands _ _ initSite.live place.call.canonical).2.2.2.2.2
  have step5 := (congrArg (fun m : Mem => m.read p) launched).trans
    (store64_outside _ _ _ p ((congrArg (fun q => 8 ≤ (p - q).toNat) initSlot).mpr (away 272 8 (by decide) (by decide))))
  have step6 : (Caller.initSite s).mem.read p = s.mem.read p := by
    rw [initSite_memory s call.running, ← frame_saved_memory .entry s]
    exact frame_saved_outside .entry s p (away 48 48 (by decide) (by decide))
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))

theorem ordinaryUpdateEncoding {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    EncodedByteList (byteView (updateSaved (updateEntry s)).mem) ((updateSaved (updateEntry s)).regs.get .rsi) m := by
  have stage := ordinaryUpdateSave call
  rw [stage.descriptor]
  refine call.input.preserved call.memory.layout call.memory.extent call.memory.inputValid ?_
  intro p h
  have kept := ordinaryUpdateSavedOutside call p (call.memory.frame_outside (.inl h))
  simpa only [byteView, Arm64.Memory.ofFn] using congrArg (fun b => some (none, b)) kept

private theorem readSizeOfBytes (left right : Mem) (p : Val)
    (same : ∀ i : Fin 8, left.read (p + BitVec.ofNat 64 i.val) = right.read (p + BitVec.ofNat 64 i.val)) :
    left.readSize .q p = right.readSize .q p := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  exact congrArg (fun b => some (none, b)) (same i)

private theorem slotDelta (sp : Val) (i : Fin 8) :
    48 ≤ (sp - 264#64 + 64#64 + BitVec.ofNat 64 i.val - (sp - 320#64)).toNat ∧
    8 ≤ (sp - 264#64 + 64#64 + BitVec.ofNat 64 i.val - (sp - 272#64)).toNat := by
  have canceled (p k a : Val) : p - 264#64 + 64#64 + k - (p - a) = k + (a - 200#64) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have constant : (-264#64 + 64#64 : Val) = -200#64 := rfl
    calc
      p + -264#64 + 64#64 + k + (-p + a) = (p + -p) + (k + (a + (-264#64 + 64#64))) := by ac_rfl
      _ = _ := by rw [constant, ← BitVec.sub_eq_add_neg p p, BitVec.sub_self, BitVec.zero_add]
  rw [canceled, canceled]
  exact (show ∀ j : Fin 8, 48 ≤ (BitVec.ofNat 64 j.val + (320#64 - 200#64)).toNat ∧
    8 ≤ (BitVec.ofNat 64 j.val + (272#64 - 200#64)).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
theorem ordinarySavedCount {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (updateSaved (updateEntry s)).mem.readSize .q ((updateSaved (updateEntry s)).regs.get .rdi + 64#64) = 0#64 := by
  have saved := ordinaryUpdateSave call
  have entered := ordinaryUpdateEntry call
  have init := callerInitialized call
  rw [saved.context]
  refine Eq.trans ?_ init.count
  apply readSizeOfBytes
  intro i
  let p := s.regs.get .rsp - 264#64 + 64#64 + BitVec.ofNat 64 i.val
  have keep : (updateSaved (updateEntry s)).mem.read p = (updateEntry s).mem.read p := by
    apply savedRead _ entered.target.live
    rw [savedBase, entered.stack, BitVec.sub_sub, show (272#64 + 48#64 : Val) = 320#64 from rfl]
    exact (slotDelta (s.regs.get .rsp) i).1
  have memory : (updateEntry s).mem = (updateSite s).mem.writeSize .q
      ((updateSite s).regs.get .rsp - 8#64) ((updateSite s).rip + 5#64) :=
    (call_operands _ _ entered.call.live entered.call.canonical).2.2.2.2.2
  have nothing := store64_outside (updateSite s).mem ((updateSite s).regs.get .rsp - 8#64)
    ((updateSite s).rip + 5#64) p (by rw [updateSlot call]; exact (slotDelta (s.regs.get .rsp) i).2)
  exact keep.trans ((congrArg (fun m : Mem => m.read p) memory).trans
    (nothing.trans (congrArg (fun m : Mem => m.read p) (updateArgsMemory (initialized s) init.live))))

set_option maxRecDepth 8192 in
theorem savedKeepsInitialized {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (awaySaves : 48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat)
    (awayLink : 8 ≤ (p - (s.regs.get .rsp - 272#64)).toNat) :
    (updateSaved (updateEntry s)).mem.read p = (initialized s).mem.read p := by
  have entry := ordinaryUpdateEntry call
  have init := callerInitialized call
  have saved : (updateSaved (updateEntry s)).mem.read p = (updateEntry s).mem.read p := by
    apply savedRead _ entry.target.live
    rw [savedBase, entry.stack, BitVec.sub_sub]
    exact awaySaves
  have launched := (call_operands _ _ entry.call.live entry.call.canonical).2.2.2.2.2
  have slot := (congrArg (fun q => 8 ≤ (p - q).toNat) (updateSlot call)).mpr awayLink
  exact saved.trans ((congrArg (fun mem : Mem => mem.read p) launched).trans
    ((store64_outside _ _ _ p slot).trans
      (congrArg (fun mem : Mem => mem.read p) (updateArgsMemory (initialized s) init.live))))

end Crypto.SHA512Blocks.X86_64.Caller
