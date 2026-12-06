import Proofs.SHA512OneShot.RISCV64CallFrameSail
import Proofs.SHA512Block.RISCV64SeedWrapperSail
import Proofs.SHA512Block.RISCV64SeedInitPublicTrace

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute callerEnter callerLeave PublicFlow publicPath)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count borrowedSegment_observed observePolyCode observePolyCode_length scalarReturn_observedPublic)

open Crypto.SHA512Block.RISCV64
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks firstPadBlock lastPadBlock)

structure WrapperSailPlacement (s : CPU) (m : ByteList) where
  save : SegmentAccess seedWrapperSave (callerEnter 208) s (seedWrapperEntered s)
  initArgs : SegmentAccess seedWrapperInitImage seedWrapperInit (seedWrapperEntered s) (seedWrapperInitEntry s)
  init : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init Crypto.SHA512.rvOps
    (seedWrapperInitEntry s) (seedWrapperInitReturn s)
  updateArgs : SegmentAccess seedWrapperUpdateImage seedWrapperUpdate (seedWrapperInitReturn s) (seedWrapperUpdateEntry s)
  update : UpdateCallPlacement (seedWrapperUpdateEntry s) m
  finalArgs : SegmentAccess seedWrapperFinalImage seedWrapperFinal (wrapperUpdateOut s m) (wrapperFinalEntry s m)
  final : FinalizeCallPlacement (wrapperFinalEntry s m) (BitVec.ofNat 64 m.bytes.size)
  status : SegmentAccess seedWrapperStatusImage seedFinalizeStatus (wrapperFinalOut s m)
    (execute seedFinalizeStatus (wrapperFinalOut s m))
  leave : SegmentAccess seedWrapperReturn (callerLeave 208)
    (execute seedFinalizeStatus (wrapperFinalOut s m)) (runSHA512 s m)

private def wrapperEntryRegs : List Reg := [0, 2, 10, 11]
private def savedRegs := (publicPath (callerEnter 208) wrapperEntryRegs).getD []
private def initRegs := (publicPath seedWrapperInit savedRegs).getD []
private def initDoneRegs : List Reg := [0, 2, 8, 9]
private def updateRegs := (publicPath seedWrapperUpdate initDoneRegs).getD []
private def updateDoneRegs : List Reg := [0, 2, 9]
private def finalRegs := (publicPath seedWrapperFinal updateDoneRegs).getD []
private def statusRegs : List Reg := [0, 2]
private def retRegs := (publicPath seedFinalizeStatus statusRegs).getD []

private theorem narrow {s t : CPU} {known expect : List Reg}
    (same : PublicFlow known s t) (subset : ∀ r, r ∈ expect → r ∈ known) : PublicFlow expect s t :=
  ⟨same.pc, fun r h => same.regs r (subset r h)⟩

set_option maxRecDepth 8192 in
private theorem initStage_count {s t : CPU} {a b : BorrowScope} {l r : ByteList}
    (ps : WrapperSailPlacement s l) (pt : WrapperSailPlacement t r)
    (is : SeedInitInput (seedWrapperInitEntry s)) (it : SeedInitInput (seedWrapperInitEntry t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow wrapperEntryRegs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedWrapperInitReturn s) ∧
      BorrowedSailTrace b.protected t es (seedWrapperInitReturn t) ∧
      PublicFlow initDoneRegs (seedWrapperInitReturn s) (seedWrapperInitReturn t) ∧ es.length ≤ 256 := by
  have saveFlow : publicPath (callerEnter 208) wrapperEntryRegs = some savedRegs := by decide +kernel
  have argsFlow : publicPath seedWrapperInit savedRegs = some initRegs := by decide +kernel
  obtain ⟨_, saveS, saveT, saved, c0⟩ := borrowedSegment_matchedPublic_count ps.save pt.save rs rt
    (by decide +kernel) (by decide +kernel) seedWrapperSave_decode saveFlow same
  obtain ⟨_, initS, initT, init, c1⟩ := borrowedSegment_matchedPublic_count ps.initArgs pt.initArgs
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) seedWrapperInitArgs_decode argsFlow saved
  have as_ := (seedWrapperInit_effect (seedWrapperEntered s)).1
  have at_ := (seedWrapperInit_effect (seedWrapperEntered t)).1
  have link := as_.ra.trans ((congrArg (· + 10#64) saved.pc).trans at_.ra.symm)
  have args : PublicFlow [0, 1, 10] (seedWrapperInitEntry s) (seedWrapperInitEntry t) := by
    refine ⟨init.pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact link
    · exact init.regs 10#5 (by decide +kernel)
  have beforeS := saveS.append initS
  have beforeT := saveT.append initT
  obtain ⟨_, calledS, calledT, c2⟩ := seedInitCall_sailTracePublic_count ps.init pt.init
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions) args
  have endS := seedInitCall_result (seedWrapperInitEntry s) is
  have endT := seedInitCall_result (seedWrapperInitEntry t) it
  refine ⟨_, beforeS.append calledS, beforeT.append calledT, ⟨endS.returns.trans (link.trans endT.returns.symm), ?_⟩, ?_⟩
  rotate_left
  · simp only [List.length_append, c0, c1]
    have short : (callerEnter 208).length + seedWrapperInit.length ≤ 128 := by decide +kernel
    omega
  intro r h
  have subset : ∀ r : Reg, r ∈ initDoneRegs → r ∈ initRegs := by decide +kernel
  have condition : ∀ r : Reg, r ∈ initDoneRegs → Crypto.SHA512.RISCV64.untouched r ∧ r ≠ 10#5 := by decide +kernel
  obtain ⟨good, other⟩ := condition r h
  exact (endS.kept r good other).trans ((init.regs r (subset r h)).trans (endT.kept r good other).symm)

set_option maxRecDepth 8192 in
private theorem updateStage_count {s t : CPU} (l r : ByteList) (sizes : l.bytes.size = r.bytes.size) {a b : BorrowScope}
    (ps : WrapperSailPlacement s l) (pt : WrapperSailPlacement t r)
    (is : WrapperInput s l) (it : WrapperInput t r)
    (rs : ScopedPermissions a (seedWrapperInitReturn s).mem) (rt : ScopedPermissions b (seedWrapperInitReturn t).mem)
    (same : PublicFlow initDoneRegs (seedWrapperInitReturn s) (seedWrapperInitReturn t))
    (source : seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)) =
      seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry t))) :
    ∃ es, BorrowedSailTrace a.protected (seedWrapperInitReturn s) es (wrapperUpdateOut s l) ∧
      BorrowedSailTrace b.protected (seedWrapperInitReturn t) es (wrapperUpdateOut t r) ∧
      PublicFlow updateDoneRegs (wrapperUpdateOut s l) (wrapperUpdateOut t r) ∧ es.length ≤ 16400 * (messageBlocks l.bytes.data).length + (l.bytes.size % 128) * 32 + 416 := by
  have flow : publicPath seedWrapperUpdate initDoneRegs = some updateRegs := by decide +kernel
  obtain ⟨_, enterS, enterT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.updateArgs pt.updateArgs rs rt
    (by decide +kernel) (by decide +kernel) seedWrapperUpdateArgs_decode flow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ updateRegs := by decide +kernel
  obtain ⟨_, updateS, updateT, c1⟩ := updateCall_sailTracePublic l r sizes ps.update pt.update is.update it.update
    (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) (narrow entered subset) source
  have as_ := (messageUpdate_reference (seedWrapperUpdateEntry s) l is.update).abi
  have at_ := (messageUpdate_reference (seedWrapperUpdateEntry t) r it.update).abi
  have cs := (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1
  have ct := (seedWrapperUpdate_effect (seedWrapperInitReturn t)).1
  have link := cs.ra.trans ((congrArg (· + 8#64) same.pc).trans ct.ra.symm)
  refine ⟨_, enterS.append updateS, enterT.append updateT, ⟨as_.returns.trans (link.trans at_.returns.symm), ?_⟩, ?_⟩
  rotate_left
  · simp only [List.length_append, c0]
    have short : seedWrapperUpdate.length ≤ 128 := by decide +kernel
    omega
  intro r h
  simp only [updateDoneRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact as_.stack.trans ((entered.regs 2#5 (by decide +kernel)).trans at_.stack.symm)
  · exact (as_.saved ⟨2, by decide⟩).trans ((entered.regs 9#5 (by decide +kernel)).trans (at_.saved ⟨2, by decide⟩).symm)

private def returnPrefix := (callerLeave 208).dropLast

private theorem messageTail (message : ByteList) (fit : message.bytes.size < 2^64) :
    (BitVec.ofNat 64 message.bytes.size).toNat % 128 = message.bytes.size % 128 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem finalReturn_abi (s : CPU) (m : ByteList) (ready : WrapperInput s m) :
    CallABIResult (wrapperFinalEntry s m) (wrapperFinalOut s m) := by
  have count := messageTail m ready.update.lengthFit
  have frame := ready.finalizeABI
  have valid : FinalABIInput (wrapperFinalEntry s m) ((BitVec.ofNat 64 m.bytes.size).toNat % 128) := by
    rw [count]
    exact frame
  have completed := (runFinalize_abi _ _ _ _ ready.final valid).1
  rw [count] at completed
  exact completed

set_option maxRecDepth 8192 in
theorem finalStage_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (l r : ByteList) (sizes : l.bytes.size = r.bytes.size)
    (ps : WrapperSailPlacement s l) (pt : WrapperSailPlacement t r)
    (is : WrapperInput s l) (it : WrapperInput t r)
    (rs : ScopedPermissions a (wrapperUpdateOut s l).mem) (rt : ScopedPermissions b (wrapperUpdateOut t r).mem)
    (same : PublicFlow updateDoneRegs (wrapperUpdateOut s l) (wrapperUpdateOut t r)) :
    ∃ es, BorrowedSailTrace a.protected (wrapperUpdateOut s l) es (runSHA512 s l) ∧
      BorrowedSailTrace b.protected (wrapperUpdateOut t r) es (runSHA512 t r) ∧ es.length ≤ 41400 := by
  have flow : publicPath seedWrapperFinal updateDoneRegs = some finalRegs := by decide +kernel
  obtain ⟨_, enterS, enterT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.finalArgs pt.finalArgs rs rt
    (by decide +kernel) (by decide +kernel) seedWrapperFinalArgs_decode flow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ finalRegs := by decide +kernel
  have eqCount := congrArg (BitVec.ofNat 64) sizes
  have tPlacement : FinalizeCallPlacement (wrapperFinalEntry t r) (BitVec.ofNat 64 l.bytes.size) := eqCount.symm ▸ pt.final
  have tInput : FinalBodyInput (seedFinalizeEntered (wrapperFinalEntry t r)) (BitVec.ofNat 64 l.bytes.size)
      (firstPadBlock r.bytes.data) (lastPadBlock r.bytes.data) := eqCount.symm ▸ it.final
  obtain ⟨events, finalS, finalT, c1⟩ := finalizeCall_sailTracePublic (BitVec.ofNat 64 l.bytes.size)
    (firstPadBlock l.bytes.data) (firstPadBlock r.bytes.data) (lastPadBlock l.bytes.data) (lastPadBlock r.bytes.data)
    ps.final tPlacement is.final tInput (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) (narrow entered subset)
  have tailS := messageTail l is.update.lengthFit
  have tailT := (congrArg (fun n : BitVec 64 => n.toNat % 128) eqCount).trans (messageTail r it.update.lengthFit)
  have lastS : BorrowedSailTrace a.protected (wrapperFinalEntry s l) events (wrapperFinalOut s l) := by
    unfold wrapperFinalOut
    rw [← tailS]
    exact finalS
  have lastT : BorrowedSailTrace b.protected (wrapperFinalEntry t r) events (wrapperFinalOut t r) := by
    unfold wrapperFinalOut
    rw [← tailT]
    exact finalT
  have beforeS := enterS.append lastS
  have beforeT := enterT.append lastT
  have fs := finalReturn_abi s l is
  have ft := finalReturn_abi t r it
  have cs := (seedWrapperFinal_effect (wrapperUpdateOut s l)).1
  have ct := (seedWrapperFinal_effect (wrapperUpdateOut t r)).1
  have link := cs.ra.trans ((congrArg (· + 8#64) same.pc).trans ct.ra.symm)
  have statusMatch : PublicFlow statusRegs (wrapperFinalOut s l) (wrapperFinalOut t r) := by
    refine ⟨fs.returns.trans (link.trans ft.returns.symm), ?_⟩
    intro r h
    simp only [statusRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact fs.stack.trans ((entered.regs 2#5 (by decide +kernel)).trans ft.stack.symm)
  have post : publicPath seedFinalizeStatus statusRegs = some retRegs := by decide +kernel
  obtain ⟨_, statusS, statusT, done, c2⟩ := borrowedSegment_matchedPublic_count ps.status pt.status
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    (by decide +kernel) (by decide +kernel) seedWrapperStatus_decode post statusMatch
  have tail : observePolyCode (callerLeave 208) (execute seedFinalizeStatus (wrapperFinalOut s l)) =
      observePolyCode (callerLeave 208) (execute seedFinalizeStatus (wrapperFinalOut t r)) := by
    rw [show callerLeave 208 = returnPrefix ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic (narrow done (by decide +kernel)) (by decide +kernel)
  have nearlyS := beforeS.append statusS
  have nearlyT := beforeT.append statusT
  have retS := borrowedSegment_observed ps.leave (by decide +kernel) (by decide +kernel) seedWrapperLeave_decode
    (rs.preserved nearlyS.permissions)
  have retT := borrowedSegment_observed pt.leave (by decide +kernel) (by decide +kernel) seedWrapperLeave_decode
    (rt.preserved nearlyT.permissions)
  refine ⟨_, nearlyS.append retS, nearlyT.append (tail.symm ▸ retT), ?_⟩
  simp only [List.length_append, c0, c2, observePolyCode_length]
  have short : seedWrapperFinal.length + seedFinalizeStatus.length + (callerLeave 208).length ≤ 256 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem runSHA512_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (l r : ByteList) (sizes : l.bytes.size = r.bytes.size)
    (ps : WrapperSailPlacement s l) (pt : WrapperSailPlacement t r)
    (is : WrapperInput s l) (it : WrapperInput t r)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow wrapperEntryRegs s t)
    (src : seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)) =
      seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry t))) :
    ∃ es, BorrowedSailTrace a.protected s es (runSHA512 s l) ∧
      BorrowedSailTrace b.protected t es (runSHA512 t r) ∧
      es.length ≤ 16400 * (messageBlocks l.bytes.data).length + (l.bytes.size % 128) * 32 + 42100 := by
  obtain ⟨_, initS, initT, initialized, c0⟩ := initStage_count ps pt is.init it.init rs rt same
  obtain ⟨_, updateS, updateT, updated, c1⟩ := updateStage_count l r sizes ps pt is it
    (rs.preserved initS.permissions) (rt.preserved initT.permissions) initialized src
  have midS := initS.append updateS
  have midT := initT.append updateT
  obtain ⟨_, finishS, finishT, c2⟩ := finalStage_sailTracePublic l r sizes ps pt is it
    (rs.preserved midS.permissions) (rt.preserved midT.permissions) updated
  refine ⟨_, midS.append finishS, midT.append finishT, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512OneShot.RISCV64
