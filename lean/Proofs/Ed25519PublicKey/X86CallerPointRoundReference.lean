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

private theorem latchAddress_of_addExit (selected masked added base : Val)
    (selectPC : selected = masked + 38#64) (maskPC : masked = added + 28#64)
    (addPC : added = base + 398#64) : selected - 101#64 = base + 363#64 := by
  rw [selectPC, maskPC, addPC, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem selectPrefix_finishPC {masked : Cpu} {pick : Bool}
    (ready : SelectLoopPlacement masked pick) :
    (selectPrefix masked 16).rip = masked.rip + 38#64 := by
  have pc := (selectPrefix_effect masked pick ready 16 (by decide)).pc
  simpa only [if_neg (by decide : ¬ (16 : Nat) < 16)] using pc

private theorem latchCanon_selected (masked added : Cpu) (base : Val) {pick : Bool}
    (ready : SelectLoopPlacement masked pick)
    (maskPC : masked.rip = added.rip + 28#64) (addPC : added.rip = base + 398#64)
    (code : canonical (base + 363#64) = true) :
    canonical ((selectPrefix masked 16).rip - 101#64) = true := by
  have address := latchAddress_of_addExit (selectPrefix masked 16).rip masked.rip added.rip base
    (selectPrefix_finishPC ready) maskPC addPC
  exact (congrArg canonical address).trans code

private theorem mulSelected_eq (s : Cpu) :
    mulSelected s = selectPrefix (mulMasked (mulAdded s)) 16 := rfl

private theorem latch_transport {original selected : Cpu} (same : original = selected)
    (checked : canonical (selected.rip - 101#64) = true) :
    canonical (original.rip - 101#64) = true :=
  same ▸ checked

private theorem ready_fromMask (added : Cpu) (live : added.ms = none)
    (select : canonical (mulMasked added).rip = true) :
    SelectLoopPlacement (mulMasked added) (scalarSelected added) :=
  let out := mulMasked_effect added live
  ⟨out.live, select, out.cursor, out.mask⟩

private theorem maskPC_fromAdd (added : Cpu) (live : added.ms = none) :
    (mulMasked added).rip = added.rip + 28#64 :=
  (mulMasked_effect added live).pc

private theorem pointLoopEntryCanon {windows root auth s}
    (images : CallerRoundImages windows root auth s) :
    canonical (imageBase windows root .pointMul + 363#64) = true :=
  (images.pointCode.code 363 (by decide +kernel)).1

private theorem latchCanon_fromCode {windows root auth s i}
    (images : CallerRoundImages windows root auth s) (core : CallerPointRoundCores windows root auth s i)
    (select : canonical (mulMasked (mulAdded s)).rip = true) :
    canonical ((mulSelected s).rip - 101#64) = true :=
  latch_transport (mulSelected_eq s)
    (latchCanon_selected (mulMasked (mulAdded s)) (mulAdded s) (imageBase windows root .pointMul)
      (ready_fromMask (mulAdded s) core.live select) (maskPC_fromAdd (mulAdded s) core.live)
      core.pc (pointLoopEntryCanon images))

private structure DoubleReferenceData (s : Cpu) : Prop where
  slots : PointSlots .doubling (pointOperands .doubling (mulDoubleEntry s))
  literal : CoefficientReads .doubling (mulDoubleEntry s)
  input : (stackPoint (pointOperands .doubling (mulDoubleEntry s)) 0).point = accumulator s
  output : (pointOperands .doubling (mulDoubleEntry s)).regs.get .rbx = s.regs.get .rsp

private def additionReturned (prior : Cpu) : Cpu :=
  pointReturned .addition (roundCallEntry .addition prior)

private structure AddReferenceData (prior : Cpu) (q : ExtendedPoint) : Prop where
  slots : PointSlots .addition (pointOperands .addition (roundCallEntry .addition prior))
  literal : CoefficientReads .addition (roundCallEntry .addition prior)
  input : (stackPoint (pointOperands .addition (roundCallEntry .addition prior)) 0).point =
    (pointAt prior ((additionReturned prior).regs.get .rsp)).point
  base : (stackPoint (pointOperands .addition (roundCallEntry .addition prior)) 128).point = q
  output : (pointOperands .addition (roundCallEntry .addition prior)).regs.get .rbx =
    (additionReturned prior).regs.get .rsp + 128#64
  unselected : (pointAt (additionReturned prior) ((additionReturned prior).regs.get .rsp)).point =
    (pointAt prior ((additionReturned prior).regs.get .rsp)).point

private theorem doubleReference_ofCore {windows root auth s i}
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s)
    (live : s.ms = none) (pc : s.rip = imageBase windows root .pointMul + 363#64)
    (core : CallerPointRoundCores windows root auth s i) : DoubleReferenceData s := by
  have zero : PointRoundCoefficient .doubling (imageBase windows root .pointMul) auth s :=
    ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  have data := callerPointCoreReference images mem live core.doubleCall zero (fun h => nomatch h)
  have snap := callerSnapshots_fromMemory (op := .doubling) images mem live pc
  exact ⟨data.slots, data.literal, congrArg PointWords.point (callerSnapshots_leftOperand snap),
    data.output.trans roundOutAddresses.1⟩

private theorem addReference_atPrior {windows root auth prior q}
    (images : CallerRoundImages windows root auth prior) (mem : PointRoundStack auth prior)
    (live : prior.ms = none) (pc : prior.rip = imageBase windows root .pointMul + 374#64)
    (coefficient : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth prior)
    (literal : PointCoefficientLiteral auth (imageBase windows root (pointRoutine .addition) + 3840#64) prior)
    (baseInput : (pointAt prior (prior.regs.get .rsp + 256#64)).point = q)
    (dispatch : CallerPointRoundDispatch .addition (imageBase windows root .pointMul) auth prior)
    (core : CallerRoundCoreProof windows root auth .addition prior) : AddReferenceData prior q := by
  have stack : (additionReturned prior).regs.get .rsp = prior.regs.get .rsp := core.rsp
  have data := callerPointCoreReference images mem live dispatch coefficient (fun _ => literal)
  have snap := callerSnapshots_fromMemory (op := .addition) images mem live pc
  have unselected := callerPointAdd_accumulator images mem live pc coefficient stack
  have atStack := congrArg (fun p => (pointAt prior p).point) stack.symm
  exact ⟨data.slots, data.literal, (congrArg PointWords.point (callerSnapshots_leftOperand snap)).trans atStack,
    (congrArg PointWords.point (callerSnapshots_rightCopy snap)).trans baseInput,
    data.output.trans (roundOutAddresses.2.trans (congrArg (· + 128#64) stack.symm)),
    (congrArg PointWords.point unselected).trans atStack⟩

private theorem addReference_ofCore {windows root auth s q i}
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s)
    (coefficient : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s)
    (literal : PointCoefficientLiteral auth (imageBase windows root .pointAdd + 3840#64) s)
    (baseInput : (pointAt (mulDoubled s) ((mulDoubled s).regs.get .rsp + 256#64)).point = q)
    (core : CallerPointRoundCores windows root auth s i) : AddReferenceData (mulDoubled s) q := by
  have doublePath : LinkedPath windows root auth s (mulDoubled s) := core.doubleCore.trace
  have doubleStack : (mulDoubled s).regs.get .rsp = s.regs.get .rsp := core.doubleCore.rsp
  have doublePC : (mulDoubled s).rip = imageBase windows root .pointMul + 374#64 := core.doubleCore.pc
  have doubleLive : (mulDoubled s).ms = none := core.doubleCore.core.returnedLive
  exact addReference_atPrior (images.follow doublePath) (mem.follow doubleStack) doubleLive doublePC
    (coefficient.follow doubleStack) (literal.follow doublePath) baseInput core.addCall core.addCore

private theorem target_ofRoundParts {windows root auth s q i}
    (core : CallerPointRoundCores windows root auth s i) (doubled : DoubleReferenceData s)
    (added : AddReferenceData (mulDoubled s) q) (select : canonical (mulMasked (mulAdded s)).rip = true)
    (latch : canonical ((mulSelected s).rip - 101#64) = true) : MulRoundData auth s q :=
  ⟨core.doubleCore.core.operands, doubled.slots, doubled.literal, core.doubleCore.core.live,
    core.doubleCore.core.link, doubled.input, doubled.output.trans core.stack.symm,
    core.addCore.core.operands, added.slots, added.literal, core.addCore.core.live,
    core.addCore.core.link, added.input, added.base, added.output, added.unselected, core.live, select, latch⟩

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
  have core := callerPointRound_cores i images mem live pc count coefficient
  have select := selectCanon_fromCode images core
  exact target_ofRoundParts core (doubleReference_ofCore images mem live pc core)
    (addReference_ofCore images mem coefficient literal baseInput core) select
    (latchCanon_fromCode images core select)

end Crypto.Ed25519.PublicKey.X86_64
