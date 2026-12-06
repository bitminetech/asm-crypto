import Proofs.Ed25519PublicKey.RISCV64CallerPointCorePrefix
import Proofs.Ed25519PublicKey.RISCV64CallerPointDouble

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

private abbrev add := PointOperation.addition

set_option maxRecDepth 8192 in
private theorem plusSecondPC (s : CPU) :
    (pointLeft add s).pc = s.pc + BitVec.ofNat 64 (byteLength (add.code.take 47)) := by
  have next : (pointLeft add s).pc = (pointDestination add s).pc + 96#64 :=
    pointSnapshot_pc (pointDestination add s) 11#5 0 16
  have delta (p : Addr) : p + BitVec.ofNat 64 (byteLength (add.code.take 14)) + 2#64 + 96#64 =
      p + BitVec.ofNat 64 (byteLength (add.code.take 47)) := by
    simp only [BitVec.add_assoc]
    rfl
  rw [next, pointDestination_pc add s, pointCoreSaved_pc add s]
  exact delta s.pc

private theorem plusSecondSource (s : CPU) : (pointLeft add s).reg 12#5 = s.reg 12#5 :=
  (pointSnapshot_keepsReg (pointDestination add s) 11#5 0 12#5 (by decide) 16).trans
    ((pointTarget_keeps (pointSaved add s) 12#5 (by decide)).trans (pointCoreSave_keeps add s 12#5 (by decide)))

set_option maxRecDepth 8192 in
private noncomputable def pointAddSecondSnapshot_fromMemory {s : CPU} (entry : PointCoreMemory add s)
    (input : PointCoreInput add s)
    {scope : Crypto.Baseline.BorrowScope}
    (front : BorrowedPhase scope.protected s (pointLeft add s)) :
    SegmentAccess pointAddSecondImage (snapshotCode 12#5 128 16) (pointLeft add s) (pointOperands add s) := by
  let ready := pointLeft add s
  let lead := add.code.take 47
  let tail := add.code.drop 79
  have program : lead ++ pointAddSecondImage ++ tail = add.code := by decide +kernel
  obtain ⟨_, ran⟩ := front
  have text := entry.text.core.native ran
  have pc : ready.pc = s.pc + BitVec.ofNat 64 (byteLength lead) := plusSecondPC s
  have even : ready.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven _ _ entry.even (by decide +kernel)
  have right : PointByteArea ready (ready.reg 12#5) 128 := by
    rw [show ready.reg 12#5 = _ from plusSecondSource s]
    exact (entry.right rfl).copy ran.permissions ran.keepsRead
  have store : PointByteArea ready (ready.reg 2#5 + BitVec.ofNat 64 128) 128 := by
    rw [show ready.reg 2#5 = _ from (pointOperand_stacks add s input).2.1]
    have area := entry.frame.slice 192 128 (by decide) (by decide) (by decide)
    have atSlot (p : Addr) : p - 64#64 + BitVec.ofNat 64 192 = p + BitVec.ofNat 64 128 := by
      rw [show BitVec.ofNat 64 192 = 64#64 + BitVec.ofNat 64 128 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [atSlot] at area
    exact area.copy ran.permissions ran.keepsRead
  exact pointSnapshot_fromMemory 12#5 (by decide) 128 lead pointAddSecondImage tail (by rw [program]; exact text)
    pc even (by decide +kernel) (by unfold ChunkPacked; decide +kernel) right store

structure PointCoreCapture (f : PointOperation) (s : CPU) (scope : Crypto.Baseline.BorrowScope) where
  prefixRun : PointCorePrefix f s scope
  first : SegmentAccess (if f.callCount = 18 then pointAddFirstImage else pointDoubleImage)
    (snapshotCode 11#5 0 16) (pointDestination f s) (pointLeft f s)
  second : f = .addition →
    SegmentAccess pointAddSecondImage (snapshotCode 12#5 128 16) (pointLeft f s) (pointOperands f s)
  trace : BorrowedPhase scope.protected s (pointOperands f s)

set_option maxRecDepth 8192 in
noncomputable def pointCoreCapture_fromMemory {f : PointOperation} {s : CPU} (entry : PointCoreMemory f s)
    (input : PointCoreInput f s) {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    PointCoreCapture f s scope := by
  let pre := pointCorePrefix_fromMemory entry rights
  let first := pointCoreFirstSnapshot_fromMemory entry input pre
  have before := rights.preserved pre.trace.permissions
  cases f
  · have a := pointAddLeft_borrowed _ first before
    have front := pre.trace.trans a
    let second := pointAddSecondSnapshot_fromMemory entry input front
    have last := pointAddRight_borrowed _ second (rights.preserved front.permissions)
    exact ⟨pre, first, fun _ => second, front.trans last⟩
  · have a := pointDoubleInput_borrowed _ first before
    exact ⟨pre, first, (fun h => nomatch h), pre.trace.trans a⟩

set_option maxRecDepth 8192 in
theorem pointBodyMemory_fromCapture {f : PointOperation} {s : CPU} (entry : PointCoreMemory f s)
    (input : PointCoreInput f s) {scope : Crypto.Baseline.BorrowScope}
    (captured : PointCoreCapture f s scope) : PointBodyMemory f s.pc (pointOperands f s) := by
  let ready := pointOperands f s
  obtain ⟨_, traced⟩ := captured.trace
  refine ⟨⟨entry.text.core.native traced, fun op => (entry.text.field op).native traced⟩, entry.even, ?_, ?_, ?_⟩
  · rw [(pointOperand_stacks f s input).2.2]
    have floor := entry.frame.slice 0 (64 + f.locals) (by omega) (by decide) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at floor
    exact floor.copy traced.permissions traced.keepsRead
  · rw [input.destination]
    exact entry.output.copy traced.permissions traced.keepsRead
  · intro addition
    exact (entry.coefficient addition).copy (traced.keepsRead _ _)

end Crypto.Ed25519.PublicKey.RISCV64
