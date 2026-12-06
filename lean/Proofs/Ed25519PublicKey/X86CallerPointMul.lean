import Proofs.Ed25519PublicKey.X86CallerPointEntryFrame
import Proofs.Ed25519PublicKey.X86CallerPointLoopFrame
import Proofs.Ed25519PublicKey.X86CallerPointOutputFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_memory frame_saved_outside frame_saved_word return_run
  restored_stack_and_link restored_register restored_live)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure PointMulCallerMemory (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  entry : PointMulEntryMemory (imageBase windows root .pointMul) auth s
  images : CallerRoundImages windows root auth s
  frame : PointRoundStack auth (mulEntered s)
  coefficient : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth (mulEntered s)
  scalar : FieldReadBytes auth (s.regs.get .rsi) 32
  out : FieldWriteBytes auth (s.regs.get .rdi) 128
  target : s.regs.get .rdi = s.regs.get .rsp + 72#64
  saved : FieldReadBytes auth (savedBase s) 56
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

private theorem callerPointSavedPosition (s : Cpu) (i : Fin 56) :
    savedBase s + BitVec.ofNat 64 i.val = callerStack s 392#64 + BitVec.ofNat 64 (392 + i.val) := by
  rw [savedBase, callerStack, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem callerPointSavedOutside (s : Cpu) (i : Fin 56)
    (stack : (mulEntered s).regs.get .rsp = callerStack s 392#64) :
    976 ≤ (savedBase s + BitVec.ofNat 64 i.val - pointRoundStackFloor (mulEntered s)).toNat := by
  have h := i.isLt
  have loc := callerPointSavedPosition s i
  rw [loc, pointRoundStackFloor, stack]
  have distance : callerStack s 392#64 + BitVec.ofNat 64 (392 + i.val) - (callerStack s 392#64 - 720#64) =
      BitVec.ofNat 64 (1112 + i.val) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    have v : BitVec.ofNat 64 (1112 + i.val) = 720#64 + BitVec.ofNat 64 (392 + i.val) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [v]
    rw [BitVec.add_comm 720#64, BitVec.add_assoc, BitVec.add_comm 720#64, BitVec.sub_add_cancel]
    ac_rfl
  rw [distance, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8192 in
private theorem pointMul_saveArea {windows root auth s}
    (entry : PointMulCallerMemory windows root auth s)
    (images : CallerRoundImages windows root auth (mulEntered s))
    (beginning : PointMulEntryProof (imageBase windows root .pointMul) auth s)
    (final : CallerPointLoop windows root auth s 256)
    (after : CallerPointEntryFrame s) (i : Fin 56) :
    let p := savedBase s + BitVec.ofNat 64 i.val
    (byteView (mulOutput s).mem).cells p = (byteView (mulSaved s).mem).cells p := by
  let p := savedBase s + BitVec.ofNat 64 i.val
  have bounds : 384 ≤ (p - callerStack s 392#64).toNat := by
    change 384 ≤ (savedBase s + BitVec.ofNat 64 i.val - callerStack s 392#64).toNat
    rw [callerPointSavedPosition, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have loop := callerPointLoop_keepsExterior ⟨beginning.pc, beginning.live, beginning.counter⟩ images
    entry.frame (after.scalar.symm ▸ entry.scalar) entry.coefficient 256 (by decide) p
    (callerPointSavedOutside s i beginning.stack)
  have copy := pointOutput_keepsSavedCells s (mulFinished s) (final.rsp.trans beginning.stack)
    (final.output.trans (after.target.trans entry.target)) final.live i
  exact copy.trans ((congrArg (fun byte : BitVec 8 => some (none, byte)) loop).trans (after.cell p bounds))

private theorem pointMul_readWord {s : Cpu} (offset : Nat) (fits : offset + 8 ≤ 56)
    (stable : ∀ i : Fin 56, let p := savedBase s + BitVec.ofNat 64 i.val
      (byteView (mulOutput s).mem).cells p = (byteView (mulSaved s).mem).cells p) :
    (mulOutput s).mem.readSize .q (savedBase s + BitVec.ofNat 64 offset) =
      (mulSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 offset) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stable ⟨offset + j.val, by have := j.isLt; omega⟩

private theorem pointMul_savedLink (s : Cpu) (live : s.ms = none) :
    (mulSaved s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [pointMul_savedMem s live, ← frame_saved_memory .entry s, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
  have eq : p = savedBase s + BitVec.ofNat 64 (48 + j.val) := by
    unfold p savedBase
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have away : 48 ≤ (p - savedBase s).toNat := by
    rw [eq, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  exact congrArg (fun b : BitVec 8 => some (none, b)) (frame_saved_outside .entry s p away)

structure CallerPointMulProof (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  native : LinkedPath windows root auth s (mulReturned s)
  placement : PointMulPlacement (imageBase windows root .pointMul) auth s
  mathReturn : MulReturnMath s
  linkedReturn : (mulReturned s).rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : (mulReturned s).regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, (mulReturned s).regs.get (savedReg i) = s.regs.get (savedReg i)
  live : (mulReturned s).ms = none

private structure CallerPointMulPrefix (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  init : PointMulEntryProof (imageBase windows root .pointMul) auth s
  loop : CallerPointLoop windows root auth s 256
  copy : PointCopyRun (imageBase windows root .pointMul) auth (mulFinished s)
  path : LinkedPath windows root auth s (mulOutput s)
  stack : (mulFinished s).regs.get .rsp = callerStack s 392#64
  target : (mulFinished s).regs.get .rbx = s.regs.get .rdi
  frame : ∀ i : Fin 56, let p := savedBase s + BitVec.ofNat 64 i.val
    (byteView (mulOutput s).mem).cells p = (byteView (mulSaved s).mem).cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem callerPointMul_prefix {windows root auth s} (entry : PointMulCallerMemory windows root auth s) :
    CallerPointMulPrefix windows root auth s := by
  let base := imageBase windows root .pointMul
  let init := pointMulEntry_fromMemory entry.entry
  let entered := callerPointEntry_frame s entry.entry.live
  have start : LinkedPath windows root auth s (mulEntered s) :=
    LinkedPath.fromScalar (routine := .pointMul) (fun _ => rfl) init.path
  let images := entry.images.follow start
  let rounds := callerPointLoop_fromMemory init images entry.frame (entered.scalar.symm ▸ entry.scalar) entry.coefficient 256 (by decide)
  let finished := mulFinished s
  have loop : LinkedPath windows root auth (mulEntered s) finished := rounds.native
  have finalImages := images.follow loop
  have sp : finished.regs.get .rsp = callerStack s 392#64 := rounds.rsp.trans init.stack
  have dst : finished.regs.get .rbx = s.regs.get .rdi := rounds.output.trans entered.target
  have read : FieldReadBytes auth (finished.regs.get .rsp) 128 := by
    have area := entry.frame.follow rounds.rsp
    have position : pointRoundStackFloor finished + BitVec.ofNat 64 720 = finished.regs.get .rsp := by
      unfold pointRoundStackFloor
      exact BitVec.sub_add_cancel _ _
    exact position ▸ roundRead area 720 128 (by decide)
  let copy := callerPointOutput_fromMemory finalImages.pointText entry.entry.code
    (by simpa only [if_neg (by decide : ¬ (256 : Nat) < 256)] using rounds.rip) rounds.live read (dst.symm ▸ entry.out)
  have copied : LinkedPath windows root auth finished (mulOutput s) :=
    LinkedPath.fromControlled (routine := .pointMul) (fun _ => rfl) copy.path
  exact ⟨init, rounds, copy, (start.trans loop).trans copied, sp, dst, pointMul_saveArea entry images init rounds entered⟩

private theorem pointMulCopy_linkWord (s : Cpu) (live : s.ms = none)
    (frame : ∀ i : Fin 56, let p := savedBase s + BitVec.ofNat 64 i.val
      (byteView (mulOutput s).mem).cells p = (byteView (mulSaved s).mem).cells p) :
    (mulOutput s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  have atLink : savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp := by rw [savedBase, BitVec.sub_add_cancel]
  have copy := pointMul_readWord 48 (by decide) frame
  rw [atLink] at copy
  exact copy.trans (pointMul_savedLink s live)

private theorem pointMulCopy_restoreSlot (s output : Cpu)
    (stack : output.regs.get .rsp = callerStack s 392#64) :
    output.regs.get .rsp + 392#64 = savedBase s := by
  rw [stack, callerStack, BitVec.sub_add_cancel]
  rfl

private theorem pointMulCopy_restoreLink (s output : Cpu)
    (slot : output.regs.get .rsp + 392#64 = savedBase s)
    (word : output.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    canonical (output.mem.readSize .q (output.regs.get .rsp + 392#64 + 48#64)) = true := by
  rw [slot, savedBase, BitVec.sub_add_cancel, word]
  exact canonicalLink

private structure PointMulEpilogue (base : Val) (auth : Authority) (s : Cpu) : Prop where
  input : PointMulReturnMemory base auth (mulOutput s)
  slot : (mulOutput s).regs.get .rsp + 392#64 = savedBase s
  linkWord : (mulOutput s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem callerPointMul_epilogue {windows root auth s} (entry : PointMulCallerMemory windows root auth s)
    (prefixState : CallerPointMulPrefix windows root auth s) :
    PointMulEpilogue (imageBase windows root .pointMul) auth s := by
  have sp : (mulOutput s).regs.get .rsp = callerStack s 392#64 :=
    prefixState.copy.rsp.trans prefixState.stack
  have slot := pointMulCopy_restoreSlot s (mulOutput s) sp
  have linkWord := pointMulCopy_linkWord s entry.entry.live prefixState.frame
  have ret := pointMulCopy_restoreLink s (mulOutput s) slot linkWord entry.link
  exact ⟨⟨prefixState.copy.text, entry.entry.code, prefixState.copy.rip, prefixState.copy.live, ret,
    slot.symm ▸ entry.saved⟩, slot, linkWord⟩

private structure PointMulNativeReturn (s output : Cpu) : Prop where
  pc : (run mulRestore output).rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : (run mulRestore output).regs.get .rsp = s.regs.get .rsp + 8#64
  regs : ∀ i : Fin 6, (run mulRestore output).regs.get (savedReg i) = s.regs.get (savedReg i)
  live : (run mulRestore output).ms = none

set_option maxRecDepth 8192 in
private theorem callerPointMul_returnRegisters (s output : Cpu) (entryLive : s.ms = none)
    (live : output.ms = none) (slot : output.regs.get .rsp + 392#64 = savedBase s)
    (returnWord : output.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (canRet : canonical (output.mem.readSize .q (output.regs.get .rsp + 392#64 + 48#64)) = true)
    (word : ∀ i : Fin 6,
      output.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
        (mulSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i))) :
    PointMulNativeReturn s output := by
  have spLink : output.regs.get .rsp + 392#64 + 48#64 = s.regs.get .rsp := by
    rw [slot, savedBase, BitVec.sub_add_cancel]
  have effect := return_run output 392#64 7 live canRet
  have back : (run mulRestore output).rip = s.mem.readSize .q (s.regs.get .rsp) := by
    unfold mulRestore
    rw [effect, (restored_stack_and_link _ _ _).2.1, spLink, returnWord]
  have returned : (run mulRestore output).regs.get .rsp = s.regs.get .rsp + 8#64 := by
    unfold mulRestore
    rw [effect, (restored_stack_and_link _ _ _).1]
    rw [slot, savedBase, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have awake : (run mulRestore output).ms = none :=
    (congrArg Cpu.ms effect).trans ((restored_live output 392#64 7).trans live)
  have restored (i : Fin 6) : (run mulRestore output).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    unfold mulRestore
    rw [effect, restored_register, slot]
    have saved := word i
    have original : (mulSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
        s.regs.get (savedReg i) := by
      rw [pointMul_savedMem s entryLive, ← frame_saved_memory .entry s]
      exact frame_saved_word .entry s i
    exact saved.trans original
  exact ⟨back, returned, restored, awake⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem callerPointMul_finish {windows root auth s} (entry : PointMulCallerMemory windows root auth s)
    (prefixState : CallerPointMulPrefix windows root auth s) : CallerPointMulProof windows root auth s := by
  let base := imageBase windows root .pointMul
  let stage := callerPointMul_epilogue entry prefixState
  let restore := callerPointMulReturn_fromMemory stage.input
  let final := callerPointMul_returnRegisters s (mulOutput s) entry.entry.live stage.input.live stage.slot
    stage.linkWord stage.input.link (fun i => pointMul_readWord (savedOffset i)
      (by unfold savedOffset; have := i.isLt; omega) prefixState.frame)
  have after : LinkedPath windows root auth (mulOutput s) (mulReturned s) :=
    LinkedPath.fromScalar (routine := .pointMul) (fun _ => rfl) (Crypto.SHA512Block.X86_64.MachineSeedPath.fragment restore)
  have native := prefixState.path.trans after
  let place : PointMulPlacement base auth s :=
    ⟨prefixState.init.save, prefixState.init.pointers, prefixState.init.snapshot, prefixState.init.neutral,
      prefixState.init.index, fun i => prefixState.loop.placements i i.isLt, prefixState.copy.placement, restore⟩
  exact ⟨native, place, ⟨pointOutput_apart s (mulFinished s) prefixState.stack (prefixState.target.trans entry.target),
    prefixState.target, prefixState.loop.live, prefixState.copy.live, stage.input.link⟩, final.pc, final.sp, final.regs, final.live⟩

theorem callerPointMul_fromMemory {windows root auth s} (entry : PointMulCallerMemory windows root auth s) :
    CallerPointMulProof windows root auth s :=
  callerPointMul_finish entry (callerPointMul_prefix entry)

end Crypto.Ed25519.PublicKey.X86_64
