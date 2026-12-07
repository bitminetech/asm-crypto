import Proofs.Ed25519PublicKey.RISCV64PointCoreSail
import Proofs.Ed25519PublicKey.RISCV64PointSnapshotAdmission
import Proofs.Ed25519PublicKey.RISCV64PointCoreFrameAdmission
import Proofs.Ed25519PublicKey.RISCV64CallerPointFieldSequence
import Proofs.Ed25519PublicKey.RISCV64CallerPointFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

structure PointCoreMemory (f : PointOperation) (s : CPU) : Prop where
  text : PointFieldLinkage f s.pc s
  even : s.pc.toNat % 2 = 0
  frame : PointByteArea s (reservedStack s f.locals - 64#64) (64 + f.locals + 112)
  output : PointByteArea s (s.reg 10#5) 128
  left : PointByteArea s (s.reg 11#5) 128
  right : f = .addition → PointByteArea s (s.reg 12#5) 128
  coefficient : f = .addition → PointCoefficientRead s (s.pc + 3080#64)

private theorem frameSavedAddress (f : PointOperation) (s : CPU) :
    reservedStack s f.locals - 64#64 + BitVec.ofNat 64 (64 + f.locals) = savedBase s := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  unfold reservedStack savedBase
  rw [Nat.add_comm f.locals 112, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem localsAligned (f : PointOperation) : (64 + f.locals) % 8 = 0 := by cases f <;> decide

private theorem targetPacking (f : PointOperation) :
    f.code.take 14 ++ f.targetImage ++ f.code.drop 15 = f.code ∧
    byteLength (f.code.take 14) + byteLength f.targetImage + 2 ≤ pointCoreExtent f ∧
    (∀ x ∈ f.targetImage, ChunkPacked x) ∧ byteLength (f.code.take 14) % 2 = 0 := by
  cases f <;> unfold ChunkPacked <;> decide +kernel

theorem pointCoreSaved_pc (f : PointOperation) (s : CPU) :
    (pointSaved f s).pc = s.pc + BitVec.ofNat 64 (byteLength (f.code.take 14)) := by
  cases f
  · change (execute (wideEnter 576) s).pc = _
    rw [run_linear_pc _ _ (by decide +kernel)]
    rfl
  · exact (caller_enter_execution s 384).2.1

theorem pointDestination_pc (f : PointOperation) (s : CPU) :
    (pointDestination f s).pc = (pointSaved f s).pc + 2#64 := rfl

private theorem targetCode_noData (s : CPU) : dataEvents pointTargetCode s = [] := rfl

theorem pointTarget_keeps (s : CPU) (r : Reg) (other : r ≠ 8#5) :
    (execute pointTargetCode s).reg r = s.reg r := by
  apply execute_keeps_register
  change (!(some (8#5 : Reg) == some r) && true) = true
  simp [Ne.symm other]

theorem pointCoreSave_keeps (f : PointOperation) (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (pointSaved f s).reg r = s.reg r := by
  have shape : (pointSaved f s).reg r = (s.put 2#5 (reservedStack s f.locals)).reg r := by
    unfold CPU.reg
    rw [(pointSaves f s).1]
  rw [shape, Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

structure PointCorePrefix (f : PointOperation) (s : CPU) (scope : Crypto.Baseline.BorrowScope) where
  save : SegmentAccess f.firstImage f.saveCode s (pointSaved f s)
  target : SegmentAccess f.targetImage pointTargetCode (pointSaved f s) (pointDestination f s)
  trace : BorrowedPhase scope.protected s (pointDestination f s)

set_option maxRecDepth 8192 in
noncomputable def pointCorePrefix_fromMemory {f : PointOperation} {s : CPU} (entry : PointCoreMemory f s)
    {scope : Crypto.Baseline.BorrowScope} (perm : ScopedPermissions scope s.mem) :
    PointCorePrefix f s scope := by
  let opened := pointSaved f s
  have frame : PointByteArea s (savedBase s) 104 := by
    rw [← frameSavedAddress f s]
    exact entry.frame.slice (64 + f.locals) 104 (by omega) (localsAligned f) (by decide)
  let save := pointCoreSave_fromMemory entry.text.core entry.even frame
  have check := save_checked f
  have first := borrowedSegmentFromPermissions save check.1 check.2 (save_decode f) perm
  have text : CallerText f.code s.pc (pointCoreExtent f) opened := by
    obtain ⟨_, scheduled⟩ := first
    exact entry.text.core.native scheduled
  have image := targetPacking f
  have pc : opened.pc = s.pc + BitVec.ofNat 64 (byteLength (f.code.take 14)) := pointCoreSaved_pc f s
  have even : opened.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven _ _ entry.even image.2.2.2
  let target : SegmentAccess f.targetImage pointTargetCode opened (pointDestination f s) :=
    segmentFromLoadedText s.pc (f.code.take 14) f.targetImage (f.code.drop 15) pointTargetCode
      pc even (by rw [image.1]; exact text.loaded) _ text.ram text.exec image.2.1 image.2.2.1
      (by rw [targetCode_noData]; simp) (by rw [targetCode_noData]; simp)
  have checked := target_checked f
  have second := borrowedSegmentFromPermissions target checked.1 checked.2 (target_decode f)
    (perm.preserved first.permissions)
  exact ⟨save, target, first.trans second⟩

private theorem firstSnapshotPacking (f : PointOperation) :
    let lead := f.code.take 15
    let image := if f.callCount = 18 then pointAddFirstImage else pointDoubleImage
    lead ++ image ++ f.code.drop 47 = f.code ∧
    byteLength lead + byteLength image + 2 ≤ pointCoreExtent f ∧
    (∀ x ∈ image, ChunkPacked x) ∧ byteLength lead % 2 = 0 ∧
    byteLength (f.code.take 14) + 2 = byteLength lead := by
  cases f <;> dsimp only <;> unfold ChunkPacked <;> decide +kernel

set_option maxRecDepth 8192 in
noncomputable def pointCoreFirstSnapshot_fromMemory {f : PointOperation} {s : CPU}
    (entry : PointCoreMemory f s) (input : PointCoreInput f s)
    {scope : Crypto.Baseline.BorrowScope} (prefixRun : PointCorePrefix f s scope) :
    SegmentAccess (if f.callCount = 18 then pointAddFirstImage else pointDoubleImage)
      (snapshotCode 11#5 0 16) (pointDestination f s) (pointLeft f s) := by
  let ready := pointDestination f s
  let lead := f.code.take 15
  let image := if f.callCount = 18 then pointAddFirstImage else pointDoubleImage
  have h := firstSnapshotPacking f
  obtain ⟨_, replay⟩ := prefixRun.trace
  have text := entry.text.core.native replay
  have pc : ready.pc = s.pc + BitVec.ofNat 64 (byteLength lead) := by
    rw [show ready.pc = _ from pointDestination_pc f s, pointCoreSaved_pc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 2 = 2#64 from rfl, ← BitVec.ofNat_add, h.2.2.2.2]
  have even : ready.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven _ _ entry.even h.2.2.2.1
  have source : ready.reg 11#5 = s.reg 11#5 :=
    (pointTarget_keeps (pointSaved f s) 11#5 (by decide)).trans (pointCoreSave_keeps f s 11#5 (by decide))
  have left : PointByteArea ready (ready.reg 11#5) 128 := by
    rw [source]
    exact entry.left.copy replay.permissions replay.keepsRead
  have target : PointByteArea ready (ready.reg 2#5 + BitVec.ofNat 64 0) 128 := by
    have same := (pointOperand_stacks f s input).1
    rw [show ready.reg 2#5 = _ from same, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have slice := entry.frame.slice 64 128 (by cases f <;> decide) (by decide) (by decide)
    have position : reservedStack s f.locals - 64#64 + BitVec.ofNat 64 64 = reservedStack s f.locals :=
      BitVec.sub_add_cancel _ _
    rw [position] at slice
    exact slice.copy replay.permissions replay.keepsRead
  exact pointSnapshot_fromMemory 11#5 (by decide) 0 lead image (f.code.drop 47)
    (by rw [show lead ++ image ++ f.code.drop 47 = _ from h.1]; exact text) pc even h.2.1 h.2.2.1 left target

end Crypto.Ed25519.PublicKey.RISCV64
