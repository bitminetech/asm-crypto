import Proofs.Ed25519PublicKey.X86CallerPointCoreReference
import Proofs.Ed25519PublicKey.X86CallerPointSnapshotValues
import Proofs.Ed25519PublicKey.X86CallerPointAddFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (ExtendedPoint)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

private theorem roundOutAddresses {s : Cpu} :
    (pointRoundStackFloor s + BitVec.ofNat 64 (roundResultOffset .doubling) = s.regs.get .rsp) ∧
    (pointRoundStackFloor s + BitVec.ofNat 64 (roundResultOffset .addition) = s.regs.get .rsp + 128#64) := by
  have first : pointRoundStackFloor s + 720#64 = s.regs.get .rsp := by
    rw [pointRoundStackFloor, BitVec.sub_add_cancel]
  refine ⟨first, ?_⟩
  rw [← first, BitVec.add_assoc]
  rfl

private theorem selectCanon_fromCode {windows root auth s i}
    (images : CallerRoundImages windows root auth s) (core : CallerPointRoundCores windows root auth s i) :
    canonical (mulMasked (mulAdded s)).rip = true := by
  have masked := mulMasked_effect (mulAdded s) core.live
  rw [show (mulMasked (mulAdded s)).rip = _ from masked.pc, core.pc, BitVec.add_assoc]
  exact (images.pointCode.code 426 (by decide +kernel)).1

private theorem latchCanon_fromCode {windows root auth s i}
    (images : CallerRoundImages windows root auth s) (core : CallerPointRoundCores windows root auth s i)
    (select : canonical (mulMasked (mulAdded s)).rip = true) :
    canonical ((mulSelected s).rip - 101#64) = true := by
  let added := mulAdded s
  let masked := mulMasked added
  have out := mulMasked_effect added core.live
  have ready : SelectLoopPlacement masked (scalarSelected added) := ⟨out.live, select, out.cursor, out.mask⟩
  have effect := selectPrefix_effect masked (scalarSelected added) ready 16 (by decide)
  have place : (mulSelected s).rip = imageBase windows root .pointMul + 464#64 := by
    rw [show (mulSelected s).rip = _ from effect.pc, if_neg (by decide : ¬ (16 : Nat) < 16),
      show masked.rip = _ from out.pc, show added.rip = _ from core.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [place, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact (images.pointCode.code 363 (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem callerPointRound_data {windows root auth s q} (i : Fin 256)
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s) (live : s.ms = none)
    (pc : s.rip = imageBase windows root .pointMul + 363#64)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (coefficient : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s)
    (literal : PointCoefficientLiteral auth (imageBase windows root .pointAdd + 3840#64) s)
    (baseInput : (pointAt (mulDoubled s) ((mulDoubled s).regs.get .rsp + 256#64)).point = q) :
    MulRoundData auth s q := by
  let doubled := mulDoubled s
  let added := mulAdded s
  have core := callerPointRound_cores i images mem live pc count coefficient
  have zero : PointRoundCoefficient .doubling (imageBase windows root .pointMul) auth s :=
    ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  have doubleData := callerPointCoreReference images mem live core.doubleCall zero (fun h => nomatch h)
  have doublePath : LinkedPath windows root auth s doubled := core.doubleCore.trace
  have doubleStack : doubled.regs.get .rsp = s.regs.get .rsp := core.doubleCore.rsp
  have doublePC : doubled.rip = imageBase windows root .pointMul + 374#64 := core.doubleCore.pc
  have doubleLive : doubled.ms = none := core.doubleCore.core.returnedLive
  have nextImage := images.follow doublePath
  have nextMemory := mem.follow doubleStack
  have nextCoeff := coefficient.follow doubleStack
  have addLiteral (h : PointOperation.addition = .addition) :
      PointCoefficientLiteral auth (imageBase windows root (pointRoutine .addition) + 3840#64) doubled :=
    literal.follow doublePath
  have addData := callerPointCoreReference nextImage nextMemory doubleLive core.addCall nextCoeff addLiteral
  have doubleSnap := callerSnapshots_fromMemory (op := .doubling) images mem live pc
  have addSnap := callerSnapshots_fromMemory (op := .addition) nextImage nextMemory doubleLive doublePC
  have doubleInput := congrArg PointWords.point (callerSnapshots_leftOperand doubleSnap)
  have addInput := congrArg PointWords.point (callerSnapshots_leftOperand addSnap)
  have baseEquality := (congrArg PointWords.point (callerSnapshots_rightCopy addSnap)).trans baseInput
  have unselected := callerPointAdd_accumulator nextImage nextMemory doubleLive doublePC nextCoeff core.addCore.rsp
  have select := selectCanon_fromCode images core
  refine ⟨core.doubleCore.core.operands, doubleData.slots, doubleData.literal, core.doubleCore.core.live,
    core.doubleCore.core.link, doubleInput, ?_, core.addCore.core.operands, addData.slots, addData.literal,
    core.addCore.core.live, core.addCore.core.link, ?_, baseEquality, ?_, ?_, core.live, select,
    latchCanon_fromCode images core select⟩
  · exact doubleData.output.trans (roundOutAddresses.1.trans core.stack.symm)
  · change _ = (pointAt doubled (added.regs.get .rsp)).point
    rw [show added.regs.get .rsp = doubled.regs.get .rsp from core.addCore.rsp]
    exact addInput
  · exact addData.output.trans (roundOutAddresses.2.trans (congrArg (· + 128#64) core.addCore.rsp.symm))
  · change (pointAt added (added.regs.get .rsp)).point = (pointAt doubled (added.regs.get .rsp)).point
    have same : (pointAt added (added.regs.get .rsp)).point = (pointAt doubled (doubled.regs.get .rsp)).point :=
      congrArg PointWords.point unselected
    exact same.trans (congrArg (fun p => (pointAt doubled p).point) core.addCore.rsp.symm)

end Crypto.Ed25519.PublicKey.X86_64
