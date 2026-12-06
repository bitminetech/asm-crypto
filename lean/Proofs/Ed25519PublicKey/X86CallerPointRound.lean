import Proofs.Ed25519PublicKey.X86CallerPointRoundCore
import Proofs.Ed25519PublicKey.X86CallerPointSelect

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)

structure CallerRoundImages (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  pointText : loaded pointMulImage (imageBase windows root .pointMul) s
  pointCode : CodeAuthority pointMulImage (imageBase windows root .pointMul) auth
  cores : ∀ op : PointOperation, PointFieldLinked op (imageBase windows root (pointRoutine op)) auth s

theorem CallerRoundImages.follow {windows root auth s t} (images : CallerRoundImages windows root auth s)
    (path : LinkedPath windows root auth s t) : CallerRoundImages windows root auth t := by
  obtain ⟨_, trace⟩ := path
  exact ⟨trace.keepsText images.pointText images.pointCode, images.pointCode,
    fun op => (images.cores op).follow ⟨_, trace⟩⟩

theorem PointRoundStack.follow {auth s t} (area : PointRoundStack auth s) (stack : t.regs.get .rsp = s.regs.get .rsp) :
    PointRoundStack auth t := by
  have base : pointRoundStackFloor t = pointRoundStackFloor s := congrArg (· - 720#64) stack
  exact ⟨base.symm ▸ area.read, base.symm ▸ area.write⟩

theorem PointRoundCoefficient.follow {op base auth s t} (coeff : PointRoundCoefficient op base auth s)
    (stack : t.regs.get .rsp = s.regs.get .rsp) : PointRoundCoefficient op base auth t := by
  have base : pointRoundStackFloor t = pointRoundStackFloor s := congrArg (· - 720#64) stack
  refine ⟨coeff.bytes, ?_, ?_⟩
  · intro h; rw [base]; exact coeff.scratch h
  · intro h j; rw [base]; exact coeff.link h j

theorem roundNativeOffsets (windows : Bool) (root : Val) (op : PointOperation) :
    imageBase windows root (pointRoutine op) = imageBase windows root .pointMul + roundTargetOffset op := by
  cases windows <;> cases op <;> simp [imageBase, x86Profile, routineExtent, pointRoutine, roundTargetOffset, BitVec.add_assoc]

private theorem roundLinkBytes {s auth} (stack : PointRoundStack auth s) :
    FieldWriteBytes auth (s.regs.get .rsp - 8#64) 8 := by
  intro j fit
  have base : s.regs.get .rsp - 8#64 = pointRoundStackFloor s + BitVec.ofNat 64 712 := by
    unfold pointRoundStackFloor
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [base, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stack.write (712 + j) (by omega)

set_option maxRecDepth 8192 in
theorem callerRoundCore_linked {windows root auth op s}
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s) (live : s.ms = none)
    (pc : s.rip = imageBase windows root .pointMul + BitVec.ofNat 64 (roundArgumentOffset op))
    (coeff : PointRoundCoefficient op (imageBase windows root .pointMul) auth s) :
    CallerPointRoundDispatch op (imageBase windows root .pointMul) auth s ∧
    CallerRoundCoreProof windows root auth op s := by
  let base := imageBase windows root .pointMul
  have canonicalTarget : canonical (base + roundTargetOffset op) = true := by
    rw [← roundNativeOffsets windows root op]
    simpa only [BitVec.add_zero] using ((images.cores op).code.code 0 (by cases op <;> decide +kernel)).1
  have dispatch := callerRoundPointDispatch_fromMemory images.pointCode images.pointText pc live (roundLinkBytes mem)
    canonicalTarget
  obtain ⟨trace, called, _⟩ := mulRoundCall_linkedTracePublic (windows := windows) (base := root) op
    dispatch.args dispatch.args dispatch.native dispatch.native live live rfl rfl
  have next := images.follow (show LinkedPath windows root auth s (roundCallEntry op s) from ⟨trace, called⟩)
  exact ⟨dispatch, pointRoundCore_fromMemory mem live images.pointCode dispatch (roundNativeOffsets windows root op)
    coeff (next.cores op)⟩

private theorem readScalarByte {auth s} (index : (s.regs.get .r12).toNat < 256)
    (area : FieldReadBytes auth (s.regs.get .rbp) 32) :
    canonical (scalarAddress s) = true ∧ auth.readable (scalarAddress s) := by
  unfold scalarAddress
  let offset := (s.regs.get .r12).toNat >>> 3
  have fit : offset < 32 := by unfold offset; rw [Nat.shiftRight_eq_div_pow]; omega
  have address : s.regs.get .r12 >>> 3 = BitVec.ofNat 64 offset := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [address]
  exact area offset fit

structure CallerPointRoundRun (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (i : Fin 256) : Prop where
  placement : MulRoundPlacement (imageBase windows root .pointMul) auth s
  path : LinkedPath windows root auth s (mulRound s)
  next : (mulRound s).rip = imageBase windows root .pointMul + (if 0 < i.val then 363#64 else 470#64)
  stack : (mulRound s).regs.get .rsp = s.regs.get .rsp
  counter : (mulRound s).regs.get .r12 = s.regs.get .r12 - 1#64
  scalar : (mulRound s).regs.get .rbp = s.regs.get .rbp
  output : (mulRound s).regs.get .rbx = s.regs.get .rbx
  live : (mulRound s).ms = none

structure CallerPointRoundCores (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (i : Fin 256) : Prop where
  doubleCall : CallerPointRoundDispatch .doubling (imageBase windows root .pointMul) auth s
  doubleCore : CallerRoundCoreProof windows root auth .doubling s
  addCall : CallerPointRoundDispatch .addition (imageBase windows root .pointMul) auth (mulDoubled s)
  addCore : CallerRoundCoreProof windows root auth .addition (mulDoubled s)
  path : LinkedPath windows root auth s (mulAdded s)
  stack : (mulAdded s).regs.get .rsp = s.regs.get .rsp
  pc : (mulAdded s).rip = imageBase windows root .pointMul + 398#64
  live : (mulAdded s).ms = none
  scalar : (mulAdded s).regs.get .rbp = s.regs.get .rbp
  output : (mulAdded s).regs.get .rbx = s.regs.get .rbx
  index : (mulAdded s).regs.get .r12 = BitVec.ofNat 64 i.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem callerPointRound_cores {windows root auth s}
    (i : Fin 256) (images : CallerRoundImages windows root auth s)
    (mem : PointRoundStack auth s) (live : s.ms = none)
    (pc : s.rip = imageBase windows root .pointMul + 363#64)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (coefficient : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s) :
    CallerPointRoundCores windows root auth s i := by
  let base := imageBase windows root .pointMul
  have zero : PointRoundCoefficient .doubling base auth s :=
    ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  obtain ⟨double, ranDouble⟩ := callerRoundCore_linked (op := .doubling) images mem live pc zero
  let doubled := mulDoubled s
  have doublePath : LinkedPath windows root auth s doubled := ranDouble.trace
  have stackDouble : doubled.regs.get .rsp = s.regs.get .rsp := ranDouble.rsp
  have pcDouble : doubled.rip = base + 374#64 := ranDouble.pc
  have liveDouble : doubled.ms = none := ranDouble.core.returnedLive
  obtain ⟨add, ranAdd⟩ := callerRoundCore_linked (op := .addition) (images.follow doublePath) (mem.follow stackDouble)
    liveDouble pcDouble (coefficient.follow stackDouble)
  let added := mulAdded s
  have addPath : LinkedPath windows root auth doubled added := ranAdd.trace
  have addStack : added.regs.get .rsp = s.regs.get .rsp := ranAdd.rsp.trans stackDouble
  have addPC : added.rip = base + 398#64 := ranAdd.pc
  have addLive : added.ms = none := ranAdd.core.returnedLive
  have corePath := doublePath.trans addPath
  have rbp : added.regs.get .rbp = s.regs.get .rbp :=
    (ranAdd.restores ⟨1, by decide⟩).trans ((roundCall_preserves add liveDouble .rbp (by decide)).trans
      ((ranDouble.restores ⟨1, by decide⟩).trans (roundCall_preserves double live .rbp (by decide))))
  have index : added.regs.get .r12 = BitVec.ofNat 64 i.val :=
    (ranAdd.restores ⟨2, by decide⟩).trans ((roundCall_preserves add liveDouble .r12 (by decide)).trans
      ((ranDouble.restores ⟨2, by decide⟩).trans ((roundCall_preserves double live .r12 (by decide)).trans count)))
  have rbx : added.regs.get .rbx = s.regs.get .rbx :=
    (ranAdd.restores ⟨0, by decide⟩).trans ((roundCall_preserves add liveDouble .rbx (by decide)).trans
      ((ranDouble.restores ⟨0, by decide⟩).trans (roundCall_preserves double live .rbx (by decide))))
  exact ⟨double, ranDouble, add, ranAdd, corePath, addStack, addPC, addLive, rbp, rbx, index⟩

private def pointRoundFinish (s : Cpu) := run mulLatchCode (selectPrefix (mulMasked s) 16)

private theorem roundFinish_eq (s : Cpu) : pointRoundFinish (mulAdded s) = mulRound s := rfl

private structure CallerPointRoundTail (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (i : Fin 256) : Prop where
  mask : MulMaskAccess (imageBase windows root .pointMul) auth s
  select : CallerPointSelection (imageBase windows root .pointMul) auth (mulMasked s)
  path : LinkedPath windows root auth s (pointRoundFinish s)
  next : (pointRoundFinish s).rip = imageBase windows root .pointMul + (if 0 < i.val then 363#64 else 470#64)
  stack : (pointRoundFinish s).regs.get .rsp = s.regs.get .rsp
  counter : (pointRoundFinish s).regs.get .r12 = s.regs.get .r12 - 1#64
  scalar : (pointRoundFinish s).regs.get .rbp = s.regs.get .rbp
  output : (pointRoundFinish s).regs.get .rbx = s.regs.get .rbx
  live : (pointRoundFinish s).ms = none

private theorem latchPreservedRegister (s : Cpu) (live : s.ms = none)
    (legal : canonical (s.rip - 101#64) = true) (r : GPR) (safe : r ≠ .r12) :
    (run mulLatchCode s).regs.get r = s.regs.get r := by
  let decrement := Crypto.X25519.Invert.X86_64.decrement
  let tick := step decrement s
  have effect := Crypto.X25519.Invert.X86_64.decrement_effect s live
  have active : tick.ms = none := (congrArg Cpu.ms effect).trans live
  have branch : tick.rip + 2#64 + (-107#64) = s.rip - 101#64 := by
    rw [show tick.rip = _ from congrArg Cpu.rip effect, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  change (step ⟨.jcc .ge (-107#64), 2⟩ tick).regs.get r = _
  rw [step_jcc _ _ active (fun _ => branch.symm ▸ legal)]
  change (step decrement s).regs.get r = _
  rw [effect, Regs.get_set_ne _ _ _ _ (Ne.symm safe)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem callerPointRound_tail {windows root auth s} (i : Fin 256)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (addPC : s.rip = imageBase windows root .pointMul + 398#64) (addLive : s.ms = none)
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s)
    (scalar : FieldReadBytes auth (s.regs.get .rbp) 32) :
    CallerPointRoundTail windows root auth s i := by
  let base := imageBase windows root .pointMul
  let added := s
  have mask := callerPointMask_fromMemory images.pointCode images.pointText addPC addLive
    (readScalarByte (by rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]; exact i.isLt)
      scalar)
  let masked := mulMasked added
  have maskEffect := mulMasked_effect added addLive
  have maskPath : LinkedPath windows root auth added masked :=
    ⟨_, mask_replaysPublic mask addLive⟩
  have maskImages := images.follow maskPath
  have atSelect : masked.rip = base + 426#64 := by
    rw [show masked.rip = _ from maskEffect.pc, addPC, BitVec.add_assoc]
    rfl
  have canonicalSelect : canonical masked.rip = true := by
    rw [atSelect]
    exact (images.pointCode.code 426 (by decide +kernel)).1
  have ready : SelectLoopPlacement masked (scalarSelected added) :=
    ⟨maskEffect.live, canonicalSelect, maskEffect.cursor, maskEffect.mask⟩
  have maskedMem := mem.follow maskEffect.stack
  have startArea : pointRoundStackFloor masked + BitVec.ofNat 64 720 = masked.regs.get .rsp := by
    unfold pointRoundStackFloor
    exact BitVec.sub_add_cancel _ _
  have left : FieldReadBytes auth (masked.regs.get .rsp) 256 := startArea ▸ roundRead maskedMem 720 256 (by decide)
  have write : FieldWriteBytes auth (masked.regs.get .rsp) 128 := startArea ▸ roundWrite maskedMem 720 128 (by decide)
  let select := callerPointSelect_fromMemory images.pointCode maskImages.pointText atSelect ready left write
  let done := selectPrefix masked 16
  have selector := selectLoop_replaysPublic (windows := windows) (base := root) ready select.words
  have doneView := selectPrefix_effect masked (scalarSelected added) ready 16 (by decide)
  have latch := mulLatch_replaysPublic (windows := windows) (base := root) doneView.live select.latch
  have path : LinkedPath windows root auth s (pointRoundFinish s) :=
    maskPath.trans (show LinkedPath windows root auth masked (pointRoundFinish s) from ⟨_, selector.append latch⟩)
  have latchPC : done.rip = base + 464#64 := by
    rw [show done.rip = _ from doneView.pc, if_neg (by decide : ¬ (16 : Nat) < 16), atSelect, BitVec.add_assoc]
    rfl
  have target : canonical (done.rip - 101#64) = true := by
    rw [latchPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (images.pointCode.code 363 (by decide +kernel)).1
  have outIndex : done.regs.get .r12 = BitVec.ofNat 64 i.val := select.index.trans (maskEffect.index.trans count)
  have control := mulLatch_effect done i doneView.live outIndex target
  have nextPC : (pointRoundFinish s).rip = base + (if 0 < i.val then 363#64 else 470#64) := by
    rw [show (pointRoundFinish s).rip = _ from control.1, latchPC]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    split <;> rfl
  have stack : (pointRoundFinish s).regs.get .rsp = s.regs.get .rsp :=
    (latchStack done doneView.live target).trans (select.stack.trans (maskEffect.stack))
  have outCount : (pointRoundFinish s).regs.get .r12 = s.regs.get .r12 - 1#64 := by
    rw [show (pointRoundFinish s).regs.get .r12 = _ from control.2.1, outIndex, count]
  have scalarPtr : (pointRoundFinish s).regs.get .rbp = s.regs.get .rbp :=
    (latchPreservedRegister done doneView.live target .rbp (by decide)).trans
      ((doneView.preserves .rbp (by decide) (by decide) (by decide)).trans
        (maskEffect.preserves .rbp (by decide) (by decide) (by decide)))
  have outputPtr : (pointRoundFinish s).regs.get .rbx = s.regs.get .rbx :=
    (latchPreservedRegister done doneView.live target .rbx (by decide)).trans
      ((doneView.preserves .rbx (by decide) (by decide) (by decide)).trans
        (maskEffect.preserves .rbx (by decide) (by decide) (by decide)))
  exact ⟨mask, select, path, nextPC, stack, outCount, scalarPtr, outputPtr, select.live⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem callerPointRound_fromMemory {windows root auth s}
    (i : Fin 256) (images : CallerRoundImages windows root auth s)
    (mem : PointRoundStack auth s) (live : s.ms = none)
    (pc : s.rip = imageBase windows root .pointMul + 363#64)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (scalar : FieldReadBytes auth (s.regs.get .rbp) 32)
    (coefficient : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s) :
    CallerPointRoundRun windows root auth s i := by
  have cores := callerPointRound_cores i images mem live pc count coefficient
  have tail := callerPointRound_tail i cores.index cores.pc cores.live (images.follow cores.path)
    (mem.follow cores.stack) (cores.scalar.symm ▸ scalar)
  have place : MulRoundPlacement (imageBase windows root .pointMul) auth s :=
    ⟨cores.doubleCall.args, cores.doubleCall.call,
      (roundNativeOffsets windows root .doubling) ▸ cores.doubleCore.core.placement,
      cores.addCall.args, cores.addCall.call,
      (roundNativeOffsets windows root .addition) ▸ cores.addCore.core.placement,
      tail.mask, tail.select.words, tail.select.latch⟩
  have out := roundFinish_eq s
  have path : LinkedPath windows root auth s (pointRoundFinish (mulAdded s)) := cores.path.trans tail.path
  exact ⟨place, out ▸ path, out ▸ tail.next, out ▸ tail.stack.trans cores.stack,
    out ▸ tail.counter.trans (congrArg (· - 1#64) (cores.index.trans count.symm)),
    out ▸ tail.scalar.trans cores.scalar, out ▸ tail.output.trans cores.output, out ▸ tail.live⟩


end Crypto.Ed25519.PublicKey.X86_64
