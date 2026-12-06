import Proofs.Ed25519PublicKey.ARM64CallerMulRound
import Proofs.Ed25519PublicKey.ARM64MulScalarPointer
import Proofs.Ed25519PublicKey.ARM64MulDestination

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem calledPointKeepsRoundInputs {root base s}
    (d : CallerMulDoubled root base s) (a : CallerMulAdded root base s) :
    (mulAdded s).readReg64 .x20 = s.readReg64 .x20 ∧ (mulAdded s).readReg64 .x21 = s.readReg64 .x21 :=
  ⟨(a.result.registers 3).trans ((addCall_keepsScalar (mulDoubled s)).trans
    ((d.result.registers 3).trans (doubleCall_keepsScalar s))),
   (a.result.registers 4).trans ((addCall_keepsCounter (mulDoubled s)).trans
    ((d.result.registers 4).trans (doubleCall_keepsCounter s)))⟩

private theorem scalarByteOffset : ∀ i : Fin 256,
    BitVec.ofNat 64 i.val >>> (3 : Nat) = BitVec.ofNat 64 (i.val / 8) := by decide +kernel

private theorem scalarGrant {root base s} (call : MulRoundCaller root base s)
    (d : CallerMulDoubled root base s) (a : CallerMulAdded root base s)
    (i : Fin 256) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    (mulAdded s).mem.canRead (scalarAddress (mulAdded s)) 1 = true := by
  have regs := calledPointKeepsRoundInputs d a
  unfold scalarAddress
  rw [regs.1, regs.2, index, scalarByteOffset]
  obtain ⟨_, ran⟩ := a.path
  exact ran.keepsReadable _ _ (call.byteRights ⟨i.val / 8, by have := i.isLt; omega⟩)

private theorem selectorStack (root : Word) : root - 768#64 = pointStackAddress root 736 := by
  unfold pointStackAddress
  rw [show 1504#64 = 768#64 + 736#64 from rfl, ← BitVec.sub_sub, show BitVec.ofNat 64 736 = 736#64 from rfl,
    BitVec.sub_add_cancel]

private theorem selectInput_fromStack {root : Word} {added masked : Arm64.State}
    (mask : MaskResult added masked)
    (stack : masked.sp = root - 768#64) (aligned : root &&& 15#64 = 0#64)
    (available : 1504 ≤ root.toNat) (rights : PointStackGrants root added) :
    SelectInput masked (scalarSelected added) := by
  constructor
  · unfold Arm64.State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr (subAligned root 768 (by omega) (by decide) aligned)
  · exact mask.cursor
  · exact mask.mask
  · intro i
    rw [mask.mem, stack, selectorStack, pointStackAddress, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (rights (736 + 8 * i.val) (by have := i.isLt; omega)).1
  · intro i
    rw [mask.mem, stack, selectorStack, pointStackAddress, wordOffset,
      ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (rights (736 + (8 * i.val + 128)) (by have := i.isLt; omega)).1
  · intro i
    rw [mask.mem, stack, selectorStack, pointStackAddress, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (rights (736 + 8 * i.val) (by have := i.isLt; omega)).2

structure CallerMulIteration (root base : Word) (s : Arm64.State) (i : Fin 256) : Prop where
  place : MulRoundPlacement base s
  backups : MulRoundResources s
  nextPC : (mulRound s).pc = base + (if i.val = 0 then 312#64 else 208#64)
  nextIndex : (mulRound s).readReg64 .x21 = BitVec.ofNat 64 i.val - 1#64
  nextStack : (mulRound s).sp = root - 768#64
  scalar : (mulRound s).readReg64 .x20 = s.readReg64 .x20
  destination : (mulRound s).readReg64 .x19 = s.readReg64 .x19
  path : LinkedPath s (mulRound s)

set_option maxRecDepth 8192 in
theorem callerMulIteration_fromCalls {root base s} (call : MulRoundCaller root base s)
    (d : CallerMulDoubled root base s) (a : CallerMulAdded root base s)
    (i : Fin 256) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    CallerMulIteration root base s i := by
  have bytes := scalarGrant call d a i index
  have mask := mulMask_effect (mulAdded s) bytes
  have ready : SelectInput (mulMasked s) (scalarSelected (mulAdded s)) :=
    selectInput_fromStack mask (mask.stack.trans a.stack) call.stackAligned call.stackFits (call.rights.transport a.path)
  have selection := selectPrefix_effect _ _ ready 16 (by decide)
  have atTail : (mulSelected s).pc = base + 304#64 := by
    rw [show (mulSelected s).pc = _ from selection.pc, show (mulMasked s).pc = _ from mask.pc,
      a.returned, if_neg (by decide : ¬ 16 < 16), BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have indexAtTail : (mulSelected s).readReg64 .x21 = BitVec.ofNat 64 i.val :=
    selection.index.trans (mask.index.trans ((calledPointKeepsRoundInputs d a).2.trans index))
  have latch := mulLatch_effect (mulSelected s) i indexAtTail
  have live : (mulRound s).status = .Running :=
    latch.status.trans (selection.status.trans (mask.status.trans a.result.placement.returned))
  obtain ⟨_, doubleRun⟩ := d.path
  obtain ⟨_, addRun⟩ := a.path
  have place : MulRoundPlacement base s :=
    ⟨call.entry, call.mulText, d.site, d.siteLive, d.entered.images.point, d.result.placement,
      d.returned, doubleRun.keepsCode call.mulText, a.site, a.siteLive, a.entered.images.point, a.result.placement,
      a.returned, addRun.keepsCode call.mulText, bytes, ready, atTail, live⟩
  have backups : MulRoundResources s :=
    ⟨d.result.frame, d.result.left, d.result.readable, a.result.frame, a.result.left, a.result.right rfl, a.result.readable⟩
  have nextPC : (mulRound s).pc = base + (if i.val = 0 then 312#64 else 208#64) := by
    rw [show (mulRound s).pc = _ from latch.pc, atTail]
    by_cases zero : i.val = 0
    · rw [zero, if_pos rfl, if_neg (by decide : ¬ 0 < 0), BitVec.add_assoc]
      rfl
    · rw [if_neg zero, if_pos (by omega : 0 < i.val), BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
  exact ⟨place, backups, nextPC, latch.counter.trans (congrArg (· - 1#64) indexAtTail),
    latch.sp.trans (selection.stack.trans (mask.stack.trans a.stack)),
    mulRound_keepsScalar place backups i ((calledPointKeepsRoundInputs d a).2.trans index),
    mulRound_keepsDestination place backups i ((calledPointKeepsRoundInputs d a).2.trans index),
    (mulRound_replays base s place).linked⟩

theorem callerMulIteration {root base s} (call : MulRoundCaller root base s)
    (i : Fin 256) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) : CallerMulIteration root base s i :=
  let d := callerMul_doubles call
  callerMulIteration_fromCalls call d (callerMul_adds call d) i index

end Crypto.Ed25519.PublicKey.ARM64
