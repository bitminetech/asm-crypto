import Proofs.SHA512Block.RISCV64SeedWrapperSail
import Proofs.SHA512Block.RISCV64SeedCalleePublicTrace
import Proofs.SHA512Block.RISCV64SeedInitPublicTrace

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute callerEnter callerLeave PublicFlow publicPath)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count borrowedSegment_observed observePolyCode observePolyCode_length scalarReturn_observedPublic)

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
private theorem initStage_count {s t : CPU} {a b : BorrowScope}
    (ps : SeedWrapperPlacement s) (pt : SeedWrapperPlacement t)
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
private theorem updateStage_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedWrapperPlacement s) (pt : SeedWrapperPlacement t)
    (is : SeedWrapperCallInputs s seedS) (it : SeedWrapperCallInputs t seedT)
    (rs : ScopedPermissions a (seedWrapperInitReturn s).mem) (rt : ScopedPermissions b (seedWrapperInitReturn t).mem)
    (same : PublicFlow initDoneRegs (seedWrapperInitReturn s) (seedWrapperInitReturn t))
    (source : seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)) =
      seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry t))) :
    ∃ es, BorrowedSailTrace a.protected (seedWrapperInitReturn s) es (seedWrapperUpdateReturn s) ∧
      BorrowedSailTrace b.protected (seedWrapperInitReturn t) es (seedWrapperUpdateReturn t) ∧
      PublicFlow updateDoneRegs (seedWrapperUpdateReturn s) (seedWrapperUpdateReturn t) ∧ es.length ≤ 4224 := by
  have flow : publicPath seedWrapperUpdate initDoneRegs = some updateRegs := by decide +kernel
  obtain ⟨_, enterS, enterT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.updateArgs pt.updateArgs rs rt
    (by decide +kernel) (by decide +kernel) seedWrapperUpdateArgs_decode flow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ updateRegs := by decide +kernel
  obtain ⟨_, updateS, updateT, c1⟩ := seedUpdateCall_sailTracePublic_count ps.update pt.update is.update it.update
    (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) (narrow entered subset) source
  have as_ := seedUpdateCall_result (seedWrapperUpdateEntry s) is.update is.updateSaved
  have at_ := seedUpdateCall_result (seedWrapperUpdateEntry t) it.update it.updateSaved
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

set_option maxRecDepth 8192 in
private theorem finalizeStage_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedWrapperPlacement s) (pt : SeedWrapperPlacement t)
    (is : SeedWrapperCallInputs s seedS) (it : SeedWrapperCallInputs t seedT)
    (rs : ScopedPermissions a (seedWrapperUpdateReturn s).mem) (rt : ScopedPermissions b (seedWrapperUpdateReturn t).mem)
    (same : PublicFlow updateDoneRegs (seedWrapperUpdateReturn s) (seedWrapperUpdateReturn t)) :
    ∃ es, BorrowedSailTrace a.protected (seedWrapperUpdateReturn s) es (seedWrapperReturned s) ∧
      BorrowedSailTrace b.protected (seedWrapperUpdateReturn t) es (seedWrapperReturned t) ∧ es.length ≤ 65792 := by
  have flow : publicPath seedWrapperFinal updateDoneRegs = some finalRegs := by decide +kernel
  obtain ⟨_, enterS, enterT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.finalArgs pt.finalArgs rs rt
    (by decide +kernel) (by decide +kernel) seedWrapperFinalArgs_decode flow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ finalRegs := by decide +kernel
  obtain ⟨_, finalS, finalT, c1⟩ := seedFinalizeCall_sailTracePublic_count ps.final pt.final is.final it.final
    (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) (narrow entered subset)
  have beforeS := enterS.append finalS
  have beforeT := enterT.append finalT
  have as_ := seedFinalizeCall_result (seedWrapperFinalEntry s) seedS is.final is.finalSaved
  have at_ := seedFinalizeCall_result (seedWrapperFinalEntry t) seedT it.final it.finalSaved
  have cs := (seedWrapperFinal_effect (seedWrapperUpdateReturn s)).1
  have ct := (seedWrapperFinal_effect (seedWrapperUpdateReturn t)).1
  have link := cs.ra.trans ((congrArg (· + 8#64) same.pc).trans ct.ra.symm)
  have statusMatch : PublicFlow statusRegs (seedWrapperFinalReturn s) (seedWrapperFinalReturn t) := by
    refine ⟨as_.returns.trans (link.trans at_.returns.symm), ?_⟩
    intro r h
    simp only [statusRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact as_.stack.trans ((entered.regs 2#5 (by decide +kernel)).trans at_.stack.symm)
  have post : publicPath seedFinalizeStatus statusRegs = some retRegs := by decide +kernel
  obtain ⟨_, statusS, statusT, done, c2⟩ := borrowedSegment_matchedPublic_count ps.status pt.status
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    (by decide +kernel) (by decide +kernel) seedWrapperStatus_decode post statusMatch
  have tail : observePolyCode (callerLeave 208) (seedWrapperReturning s) =
      observePolyCode (callerLeave 208) (seedWrapperReturning t) := by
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
theorem seedWrapper_sailTracePublic_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedWrapperPlacement s) (pt : SeedWrapperPlacement t)
    (is : SeedWrapperCallInputs s seedS) (it : SeedWrapperCallInputs t seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (source : seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)) =
      seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry t))) :
    ∃ es, BorrowedSailTrace a.protected s es (seedWrapperReturned s) ∧
      BorrowedSailTrace b.protected t es (seedWrapperReturned t) ∧ es.length ≤ 70400 := by
  obtain ⟨_, initS, initT, initialized, c0⟩ := initStage_count ps pt is.init it.init rs rt same
  obtain ⟨_, updateS, updateT, updated, c1⟩ := updateStage_count ps pt is it
    (rs.preserved initS.permissions) (rt.preserved initT.permissions) initialized source
  have pastS := initS.append updateS
  have pastT := initT.append updateT
  obtain ⟨_, finishS, finishT, c2⟩ := finalizeStage_count ps pt is it
    (rs.preserved pastS.permissions) (rt.preserved pastT.permissions) updated
  refine ⟨_, pastS.append finishS, pastT.append finishT, ?_⟩
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem seedWrapper_sailTracePublic {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedWrapperPlacement s) (pt : SeedWrapperPlacement t)
    (is : SeedWrapperCallInputs s seedS) (it : SeedWrapperCallInputs t seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (source : seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)) =
      seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry t))) :
    ∃ es, BorrowedSailTrace a.protected s es (seedWrapperReturned s) ∧
      BorrowedSailTrace b.protected t es (seedWrapperReturned t) := by
  obtain ⟨es, a, b, _⟩ := seedWrapper_sailTracePublic_count ps pt is it rs rt same source
  exact ⟨es, a, b⟩

end Crypto.SHA512Block.RISCV64
