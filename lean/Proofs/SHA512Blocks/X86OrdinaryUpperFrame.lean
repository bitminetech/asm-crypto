import Proofs.SHA512Blocks.X86OrdinaryWrapperReturn

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot (frameOffset)
open Crypto.X86_64 (byteView_read savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.X86_64 (store64_outside savedBase savedOffset frame_saved_word frame_saved_memory
  restored_register)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure UpdatePrivateGaps (s : Cpu) (p : Val) : Prop where
  call : 8 ≤ (p - (s.regs.get .rsp - 336#64)).toNat
  args : 8 ≤ (p - (s.regs.get .rsp - 328#64)).toNat
  save : 48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat
  count : 8 ≤ (p - (s.regs.get .rsp - 264#64 + 64#64)).toNat
  frame : 696 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat
  state : 64 ≤ (p - (s.regs.get .rsp - 264#64)).toNat
  copy : 128 ≤ (p - (s.regs.get .rsp - 192#64)).toNat

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem ordinaryBeforeInitCallerSaves {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (saveAway : 48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat)
    (linkAway : 8 ≤ (p - (s.regs.get .rsp - 272#64)).toNat)
    (stateAway : 72 ≤ (p - (s.regs.get .rsp - 264#64)).toNat) :
    (updateSaved (updateEntry s)).mem.read p = (Caller.initSite s).mem.read p := by
  have entry := ordinaryUpdateEntry call
  have init := callerInitialized call
  have initSite := initSite_view (callerInitMemory call)
  have place := callerInitPlacement call
  have initSlot : (Caller.initSite s).regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := by
    rw [initSite.sp, BitVec.sub_sub]; rfl
  have step1 : (updateSaved (updateEntry s)).mem.read p = (updateEntry s).mem.read p := by
    apply savedRead _ entry.target.live
    rw [savedBase, entry.stack, BitVec.sub_sub, show (272#64 + 48#64 : Val) = 320#64 from rfl]
    exact saveAway
  have entered : (updateEntry s).mem = (updateSite s).mem.writeSize .q
      ((updateSite s).regs.get .rsp - 8#64) ((updateSite s).rip + 5#64) :=
    (call_operands _ _ entry.call.live entry.call.canonical).2.2.2.2.2
  have step2 := (congrArg (fun m : Mem => m.read p) entered).trans
    (store64_outside _ _ _ p ((congrArg (fun q => 8 ≤ (p - q).toNat) (updateSlot call)).mpr (linkAway)))
  have step3 := congrArg (fun m : Mem => m.read p) (updateArgsMemory (initialized s) init.live)
  have step4 : (initialized s).mem.read p = (initEntry s).mem.read p := by
    rw [← byteView_read, ← byteView_read (initEntry s).mem, init.memory]
    exact read8_of_cell _ (writeWords_outside _ _ _ 9 p (stateAway))
  have launched : (initEntry s).mem = (Caller.initSite s).mem.writeSize .q
      ((Caller.initSite s).regs.get .rsp - 8#64) ((Caller.initSite s).rip + 5#64) :=
    (call_operands _ _ initSite.live place.call.canonical).2.2.2.2.2
  have step5 := (congrArg (fun m : Mem => m.read p) launched).trans
    (store64_outside _ _ _ p ((congrArg (fun q => 8 ≤ (p - q).toNat) initSlot).mpr (linkAway)))
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem ordinaryUpdateKeptByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (gaps : UpdatePrivateGaps s p) :
    (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).mem.read p = (updateSaved (updateEntry s)).mem.read p := by
  let entry := updateEntry s
  let before := afterBlocks entry
  let start := tailCopyStart before
  let n := tailLength m
  let done := tailCopied before n
  have setup := ordinaryTailSetup caller
  have front := ordinaryUpdateEntry caller
  have copy := tailCopyPrefix_effect start setup.input n (Nat.le_refl _)
  have tail := copyTest_effect (seedCopyPrefix start n) copy.live (by rw [copy.pc]; exact setup.input.exit)
  obtain ⟨callGap, argsGap, saveGap, countGap, frameGap, stateGap, copyGap⟩ := gaps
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
  exact (congrArg (fun mem : Mem => mem.read p) (ordinaryUpdateReturn caller).memory).trans
    (prefixKeeps.trans ((congrArg (fun mem : Mem => mem.read p) noArgsWrite).trans keptSaved))
private theorem upperDelta (s : Cpu) (k : Fin 48) :
    let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 k.val
    UpdatePrivateGaps s p ∧ FinalPrivateGaps s p ∧
      8 ≤ (p - (s.regs.get .rsp - 272#64)).toNat ∧
      72 ≤ (p - (s.regs.get .rsp - 264#64)).toNat := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc, cancel] <;>
    revert k <;> decide +kernel

private theorem callSiteKeepsUpper {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (k : Fin 48) :
    let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 k.val
    (arbitraryFinalEntry s (ordinaryLength m)).mem.read p = (Caller.initSite s).mem.read p := by
  let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 k.val
  let prior := arbitraryUpdated s (ordinaryLength m)
  let site := arbitraryFinalSite s (ordinaryLength m)
  let final := arbitraryFinalEntry s (ordinaryLength m)
  have advance := ordinaryFinalDispatch caller
  have result := ordinaryUpdateReturn caller
  have eq : prior = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) (ordinaryTailLength caller)
  have dst : site.regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := by
    have actual := seedCall_replays Crypto.SHA512CallerRebindImage.X86_64.entry base
      (logicalAuthority base s m extent) site 48 443#64 (by decide) wrapperDispatches.2.2 advance.call
    exact actual.stack.symm.trans advance.stack
  have wrote : final.mem = site.mem.writeSize .q (site.regs.get .rsp - 8#64) (site.rip + 5#64) :=
    (call_operands site 443#64 advance.call.live advance.call.canonical).2.2.2.2.2
  have noStore : site.mem = prior.mem := (finalArgsView prior ((congrArg Cpu.ms eq).trans result.live)).2.2.1
  have keep := upperDelta s k
  exact (congrArg (fun mem : Mem => mem.read p) wrote).trans
    ((store64_outside _ _ _ p ((congrArg (fun q => 8 ≤ (p - q).toNat) dst).mpr keep.2.2.1)).trans
      ((congrArg (fun mem : Mem => mem.read p) noStore).trans
        ((congrArg (fun u : Cpu => u.mem.read p) eq).trans
          ((ordinaryUpdateKeptByte caller p keep.1).trans
            (ordinaryBeforeInitCallerSaves caller p keep.1.save keep.2.2.1 keep.2.2.2)))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3300000 in
theorem ordinaryWrapperSavedWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 6) :
    (arbitraryFinalized s (ordinaryLength m)).mem.readSize .q
        (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  let addr := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)
  let final := arbitraryFinalized s (ordinaryLength m)
  have prior : (Caller.initSite s).mem.readSize .q addr = s.regs.get (savedReg i) := by
    rw [initSite_memory s caller.running, ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  have offset : savedOffset i + 8 ≤ 48 := by
    unfold savedOffset
    have := i.isLt
    omega
  refine Eq.trans ?_ prior
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let k : Fin 48 := ⟨savedOffset i + j, by omega⟩
  let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 k.val
  have addrEq : addr + BitVec.ofNat 64 j = p := by
    unfold addr p k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [addrEq]
  have inFrame : (callMemory base s extent).frame.Contains p := by
    unfold p
    rw [callerFrameAddress s 48 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.memory.frameValid _ (by change 984 + k.val < 1032; have := k.isLt; omega)
  have keeps := ordinaryFinalKeepsByte caller p (upperDelta s k).2.1
    (fun hit => caller.memory.digestFrame p ⟨hit, inFrame⟩)
  exact (congrArg (fun mem : Mem => mem.read p) (ordinaryFinalReturn caller).memory).trans
    (keeps.trans (callSiteKeepsUpper caller k))

theorem ordinaryWrapperSaved {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 6) :
    (arbitraryDone s (ordinaryLength m)).regs.get (savedReg i) = s.regs.get (savedReg i) :=
  ((ordinaryWrapperReturn caller).savedWords i).trans (ordinaryWrapperSavedWord caller i)

end Crypto.SHA512Blocks.X86_64.Caller
