import Proofs.SHA512Block.RISCV64SeedUpdateCallSail
import Proofs.SHA512Block.RISCV64SeedFinalizeFrameSail
import Proofs.SHA512OneShot.RISCV64UpdateBodySail
import Proofs.SHA512OneShot.RISCV64FinalizeBodySail
import Proofs.SHA512OneShot.RISCV64WrapperResult

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count borrowedSegment_observed
  observePolyCode observePolyCode_length scalarReturn_observedPublic)

private def entryRegs : List Reg := [0, 2, 10, 11]
private def openedRegs := (publicPath (callerEnter 0) entryRegs).getD []
private def tailRegs : List Reg := [0, 2]
private def returnRegs := (publicPath seedFinalizeStatus tailRegs).getD []
private def returnPrefix := (callerLeave 0).dropLast

private theorem returnObserved {s t : CPU} (same : PublicFlow returnRegs s t) :
    observePolyCode (callerLeave 0) s = observePolyCode (callerLeave 0) t := by
  have shape : callerLeave 0 = returnPrefix ++ [Crypto.SHA512Block.RISCV64.scalar .ret 2] := by decide +kernel
  have kept : ∀ r : Reg, r ∈ [0, 2] → r ∈ returnRegs := by decide +kernel
  rw [shape]
  exact scalarReturn_observedPublic ⟨same.pc, fun r h => same.regs r (kept r h)⟩ (by decide +kernel)

private theorem tailFlow {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    PublicFlow tailRegs s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [tailRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact stack

private theorem openFlow {s t : CPU} (same : PublicFlow openedRegs s t) : PublicFlow entryRegs s t :=
  ⟨same.pc, fun r h => same.regs r ((by decide +kernel : ∀ r : Reg, r ∈ entryRegs → r ∈ openedRegs) r h)⟩

structure UpdateCallPlacement (s : CPU) (message : ByteList) where
  enter : SegmentAccess seedUpdateSaveImage (callerEnter 0) s (seedUpdateEntered s)
  body : UpdateBodyPlacement (seedUpdateEntered s) message
  status : SegmentAccess seedUpdateStatusImage seedFinalizeStatus (enteredBody (seedUpdateEntered s) message)
    (execute seedFinalizeStatus (enteredBody (seedUpdateEntered s) message))
  leave : SegmentAccess seedUpdateReturnImage (callerLeave 0)
    (execute seedFinalizeStatus (enteredBody (seedUpdateEntered s) message)) (messageUpdate s message)

private theorem updateTraceInput (s : CPU) (message : ByteList) (ready : UpdateReferenceInput s message) :
    UpdateTraceInput (seedUpdateEntered s) message :=
  ⟨ready.lengthFit, ready.abi.empty, ready.descriptor.count, ready.abi.ready⟩

private theorem bodyPCStack (s : CPU) (message : ByteList) (ready : UpdateReferenceInput s message) :
    (enteredBody (seedUpdateEntered s) message).pc = (seedUpdateEntered s).pc + 146#64 ∧
    (enteredBody (seedUpdateEntered s) message).reg 2#5 = (seedUpdateEntered s).reg 2#5 := by
  let f := seedUpdateEntered s
  let d := seedUpdateBeforeBlocks f
  let blocks := messageBlocks message.bytes.data
  let length := BitVec.ofNat 64 message.bytes.size
  let tail := message.bytes.size % 128
  have early := emptyUpdate_effect f length ready.abi.empty ready.descriptor.count
  have n : d.reg 18#5 >>> 7 = BitVec.ofNat 64 blocks.length := by
    rw [show d.reg 18#5 = _ from early.bytes]
    exact fullBlocks message ready.lengthFit
  have size : (d.reg 18#5).toNat % 128 = tail := by
    rw [show d.reg 18#5 = _ from early.bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ready.lengthFit]
  have data := updateData_effect d blocks n ready.abi.ready ready.abi.copyApart
  rw [size] at data
  refine ⟨?_, data.stack.trans early.stack⟩
  change (copyEnd d blocks.length tail).pc = _
  rw [data.cursor, show d.pc = _ from early.cursor, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem updateCall_sailTracePublic {s t : CPU} {a b : BorrowScope} (l r : ByteList)
    (sizes : l.bytes.size = r.bytes.size)
    (ps : UpdateCallPlacement s l) (pt : UpdateCallPlacement t r)
    (is : UpdateReferenceInput s l) (it : UpdateReferenceInput t r)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow entryRegs s t)
    (source : seedUpdateInput (seedUpdateEntered s) = seedUpdateInput (seedUpdateEntered t)) :
    ∃ es, BorrowedSailTrace a.protected s es (messageUpdate s l) ∧
      BorrowedSailTrace b.protected t es (messageUpdate t r) ∧
      es.length ≤ 16400 * (messageBlocks l.bytes.data).length + (l.bytes.size % 128) * 32 + 288 := by
  have begin : publicPath (callerEnter 0) entryRegs = some openedRegs := by decide +kernel
  obtain ⟨_, saveS, saveT, opened, setup⟩ := borrowedSegment_matchedPublic_count ps.enter pt.enter rs rt
    (by decide +kernel) (by decide +kernel) seedUpdateSave_decode begin same
  obtain ⟨_, updateS, updateT, count⟩ := updateBody_sailTracePublic l r sizes ps.body pt.body
    (updateTraceInput s l is) (updateTraceInput t r it)
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions) (openFlow opened) source
  have midS := saveS.append updateS
  have midT := saveT.append updateT
  have ls := bodyPCStack s l is
  have lt := bodyPCStack t r it
  have pc := ls.1.trans ((congrArg (· + 146#64) opened.pc).trans lt.1.symm)
  have sp := ls.2.trans ((opened.regs 2#5 (by decide +kernel)).trans lt.2.symm)
  have statusFlow : publicPath seedFinalizeStatus tailRegs = some returnRegs := by decide +kernel
  obtain ⟨_, statusS, statusT, done, c2⟩ := borrowedSegment_matchedPublic_count ps.status pt.status
    (rs.preserved midS.permissions) (rt.preserved midT.permissions)
    (by decide +kernel) (by decide +kernel) seedUpdateStatus_decode statusFlow (tailFlow pc sp)
  have beforeS := midS.append statusS
  have beforeT := midT.append statusT
  have retS := borrowedSegment_observed ps.leave (by decide +kernel) (by decide +kernel) seedUpdateTail_decode
    (rs.preserved beforeS.permissions)
  have retT := borrowedSegment_observed pt.leave (by decide +kernel) (by decide +kernel) seedUpdateTail_decode
    (rt.preserved beforeT.permissions)
  refine ⟨_, beforeS.append retS, beforeT.append ((returnObserved done).symm ▸ retT), ?_⟩
  simp only [List.length_append, setup, c2, observePolyCode_length]
  have short : (callerEnter 0).length + seedFinalizeStatus.length + (callerLeave 0).length ≤ 128 := by decide +kernel
  omega

structure FinalizeCallPlacement (s : CPU) (count : BitVec 64) where
  enter : SegmentAccess seedFinalizeFrameImage (callerEnter 0) s (seedFinalizeEntered s)
  body : FinalBodyPlacement (seedFinalizeEntered s) count
  status : SegmentAccess seedFinalizeStatusImage seedFinalizeStatus (finalBody (seedFinalizeEntered s) (count.toNat % 128))
    (execute seedFinalizeStatus (finalBody (seedFinalizeEntered s) (count.toNat % 128)))
  leave : SegmentAccess seedFinalizeReturnImage (callerLeave 0)
    (execute seedFinalizeStatus (finalBody (seedFinalizeEntered s) (count.toNat % 128))) (runFinalize s (count.toNat % 128))

set_option maxRecDepth 8192 in
theorem finalizeCall_sailTracePublic {s t : CPU} {a b : BorrowScope} (count : BitVec 64)
    (firstS firstT lastS lastT : Block)
    (ps : FinalizeCallPlacement s count) (pt : FinalizeCallPlacement t count)
    (is : FinalBodyInput (seedFinalizeEntered s) count firstS lastS)
    (it : FinalBodyInput (seedFinalizeEntered t) count firstT lastT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow entryRegs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (runFinalize s (count.toNat % 128)) ∧
      BorrowedSailTrace b.protected t es (runFinalize t (count.toNat % 128)) ∧ es.length ≤ 41100 := by
  have begin : publicPath (callerEnter 0) entryRegs = some openedRegs := by decide +kernel
  obtain ⟨_, saveS, saveT, opened, setup⟩ := borrowedSegment_matchedPublic_count ps.enter pt.enter rs rt
    (by decide +kernel) (by decide +kernel) seedFinalizeFrame_decode begin same
  obtain ⟨_, finalS, finalT, finalized, size⟩ := finalBody_sailTracePublic count firstS firstT lastS lastT ps.body pt.body is it
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions) (openFlow opened)
  have midS := saveS.append finalS
  have midT := saveT.append finalT
  have statusFlow : publicPath seedFinalizeStatus tailRegs = some returnRegs := by decide +kernel
  obtain ⟨_, statusS, statusT, done, c2⟩ := borrowedSegment_matchedPublic_count ps.status pt.status
    (rs.preserved midS.permissions) (rt.preserved midT.permissions)
    (by decide +kernel) (by decide +kernel) seedFinalizeStatus_decode statusFlow
    (tailFlow finalized.pc (finalized.regs 2#5 (by decide)))
  have beforeS := midS.append statusS
  have beforeT := midT.append statusT
  have retS := borrowedSegment_observed ps.leave (by decide +kernel) (by decide +kernel) seedFinalizeLeave_decode
    (rs.preserved beforeS.permissions)
  have retT := borrowedSegment_observed pt.leave (by decide +kernel) (by decide +kernel) seedFinalizeLeave_decode
    (rt.preserved beforeT.permissions)
  refine ⟨_, beforeS.append retS, beforeT.append ((returnObserved done).symm ▸ retT), ?_⟩
  simp only [List.length_append, setup, c2, observePolyCode_length]
  have short : (callerEnter 0).length + seedFinalizeStatus.length + (callerLeave 0).length ≤ 128 := by decide +kernel
  omega

end Crypto.SHA512OneShot.RISCV64
