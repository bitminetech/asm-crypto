import Proofs.Ed25519PublicKey.RISCV64ExpandExecution
import Proofs.Ed25519PublicKey.RISCV64ExpandWrapper
import Proofs.SHA512Block.RISCV64SeedWrapperPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute callerEnter callerLeave PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64
  (scalar seedWrapperSource seedWrapper_updateSource seedWrapper_sailTracePublic_count seedWrapper_abi wrapperInner_stack
   seedUpdateInput seedUpdateEntered seedWrapperUpdateEntry seedFinalizeStatus_effect)

private def enterRegs : List Reg := [0, 2, 10, 11]
private def savedRegs := (publicPath (callerEnter 64) enterRegs).getD []
private def headerRegs := (publicPath expandHeader savedRegs).getD []
private def copyRegs := (publicPath expandCopy headerRegs).getD []
private def callRegs := (publicPath expandCall copyRegs).getD []

set_option maxRecDepth 8192 in
private theorem expandSetupTrace_count {s t : CPU} {a b : BorrowScope}
    (ps : ExpandSetupPlacement s) (pt : ExpandSetupPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow enterRegs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (expandSeedHashEntry s) ∧
      BorrowedSailTrace b.protected t es (expandSeedHashEntry t) ∧
      PublicFlow [0, 2, 10, 11] (expandSeedHashEntry s) (expandSeedHashEntry t) ∧ es.length ≤ 128 := by
  have saveFlow : publicPath (callerEnter 64) enterRegs = some savedRegs := by decide +kernel
  have headerFlow : publicPath expandHeader savedRegs = some headerRegs := by decide +kernel
  have copyFlow : publicPath expandCopy headerRegs = some copyRegs := by decide +kernel
  have callFlow : publicPath expandCall copyRegs = some callRegs := by decide +kernel
  obtain ⟨_, saveS, saveT, saved, c0⟩ := borrowedSegment_matchedPublic_count ps.save pt.save rs rt
    (by decide +kernel) (by decide +kernel) expandSave_decode saveFlow same
  obtain ⟨_, hdrS, hdrT, header, c1⟩ := borrowedSegment_matchedPublic_count ps.header pt.header
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) expandHeader_decode headerFlow saved
  have beforeS := saveS.append hdrS
  have beforeT := saveT.append hdrT
  obtain ⟨_, copyS, copyT, copied, c2⟩ := borrowedSegment_matchedPublic_count ps.copy pt.copy
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    (by decide +kernel) (by decide +kernel) expandCopy_decode copyFlow header
  have preS := beforeS.append copyS
  have preT := beforeT.append copyT
  obtain ⟨_, calledS, calledT, args, c3⟩ := borrowedSegment_matchedPublic_count ps.call pt.call
    (rs.preserved preS.permissions) (rt.preserved preT.permissions)
    (by decide +kernel) (by decide +kernel) expandCall_decode callFlow copied
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ callRegs := by decide +kernel
  refine ⟨_, preS.append calledS, preT.append calledT, ⟨args.pc, fun r h => args.regs r (subset r h)⟩, ?_⟩
  simp only [List.length_append, c0, c1, c2, c3]
  decide +kernel

private def pruneInputs : List Reg := [0, 2, 8]
private def pruneLoadRegs := (publicPath clampLoadCode pruneInputs).getD []
private def pruneStoreRegs := (publicPath clampStoreCode pruneInputs).getD []
private def returnPrefix := (callerLeave 64).dropLast

set_option maxRecDepth 8192 in
private theorem expandPruneTrace_count {s t : CPU} {a b : BorrowScope}
    (ps : PrunePlacement s) (pt : PrunePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow pruneInputs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (expandAfterPrune s) ∧
      BorrowedSailTrace b.protected t es (expandAfterPrune t) ∧ es.length ≤ 128 := by
  have loadFlow : publicPath clampLoadCode pruneInputs = some pruneLoadRegs := by decide +kernel
  have storeFlow : publicPath clampStoreCode pruneInputs = some pruneStoreRegs := by decide +kernel
  obtain ⟨_, loadS, loadT, loaded, c0⟩ := borrowedSegment_matchedPublic_count ps.load pt.load rs rt
    (by decide +kernel) (by decide +kernel) expandPruneLoad_decode loadFlow same
  have orS := clampOr_borrowed ps.fetch ps.opcode (rs.preserved loadS.permissions)
  have orT := clampOr_borrowed pt.fetch pt.opcode (rt.preserved loadT.permissions)
  have orTrace : [[Access.fetch (clampLoaded s).pc 4]] = [[Access.fetch (clampLoaded t).pc 4]] :=
    congrArg (fun pc => [[Access.fetch pc 4]]) loaded.pc
  have beforeS := loadS.append orS
  have beforeT := loadT.append (orTrace.symm ▸ orT)
  have inStore : PublicFlow pruneInputs (clampMasked s) (clampMasked t) := by
    refine ⟨congrArg (· + 4#64) loaded.pc, ?_⟩
    intro r member
    have small : ∀ r : Reg, r ∈ pruneInputs → r ∈ pruneLoadRegs := by decide +kernel
    have kept (u : CPU) : (clampMasked u).reg r = (clampLoaded u).reg r := by
      have spare : r ≠ 5#5 := by
        intro h
        subst r
        exact (by decide +kernel : 5#5 ∉ pruneInputs) member
      by_cases zero : r = 0#5
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      unfold clampMasked clampOr NativeOp.step
      simp [Crypto.RISCV64.reg_put, spare, zero]
    exact (kept s).trans ((loaded.regs r (small r member)).trans (kept t).symm)
  obtain ⟨_, storeS, storeT, pruned, c1⟩ := borrowedSegment_matchedPublic_count ps.store pt.store
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    (by decide +kernel) (by decide +kernel) expandPruneStore_decode storeFlow inStore
  rw [← runPrune_split] at storeS storeT
  rw [← runPrune_split s, ← runPrune_split t] at pruned
  have outS := beforeS.append storeS
  have outT := beforeT.append storeT
  have observed : observePolyCode (callerLeave 64) (runPrune s) = observePolyCode (callerLeave 64) (runPrune t) := by
    have subset : ∀ r : Reg, r ∈ [0, 2] → r ∈ pruneStoreRegs := by decide +kernel
    rw [show callerLeave 64 = returnPrefix ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic ⟨pruned.pc, fun r h => pruned.regs r (subset r h)⟩ (by decide +kernel)
  have retS := borrowedSegment_observed ps.leave (by decide +kernel) (by decide +kernel) expandPruneLeave_decode
    (rs.preserved outS.permissions)
  have retT := borrowedSegment_observed pt.leave (by decide +kernel) (by decide +kernel) expandPruneLeave_decode
    (rt.preserved outT.permissions)
  refine ⟨_, outS.append retS, outT.append (observed.symm ▸ retT), ?_⟩
  simp only [List.length_append, List.length_singleton, c0, c1, observePolyCode_length]
  decide +kernel

private theorem expandSavePublicSP {s t : CPU} (same : s.reg 2#5 = t.reg 2#5) :
    (expandSave s).reg 2#5 = (expandSave t).reg 2#5 := by
  have frame (u : CPU) : (expandSave u).reg 2#5 = u.reg 2#5 - 176#64 := by
    let next := u.put 2#5 (Crypto.Poly1305.RISCV64.reservedStack u 64)
    have shape : (expandSave u).regs = next.regs :=
      (Crypto.Poly1305.RISCV64.caller_enter_execution u 64).1
    have stack : (expandSave u).reg 2#5 = next.reg 2#5 := by
      unfold Crypto.RISCV64.CPU.reg
      rw [shape]
    rw [stack]
    unfold next
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_pos rfl]
    rfl
  exact (frame s).trans ((congrArg (· - 176#64) same).trans (frame t).symm)

set_option maxRecDepth 8192 in
theorem expand_sailTracePublic_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : ExpandPlacement s) (pt : ExpandPlacement t)
    (is : ExpandInvocation s seedS) (it : ExpandInvocation t seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (expandReturned s) ∧ BorrowedSailTrace b.protected t es (expandReturned t) ∧ es.length ≤ 70656 := by
  obtain ⟨_, setupS, setupT, called, c0⟩ := expandSetupTrace_count ps.beforeHash pt.beforeHash rs rt same
  have vs := expandHashEntry_effect (expandSave s) seedS is.imageInput
  have vt := expandHashEntry_effect (expandSave t) seedT it.imageInput
  have inputS := seedWrapper_updateSource (expandSeedHashEntry s) seedS is.callInputs.init
    (expandHash_geometry (expandSave s) seedS is.imageInput)
  have inputT := seedWrapper_updateSource (expandSeedHashEntry t) seedT it.callInputs.init
    (expandHash_geometry (expandSave t) seedT it.imageInput)
  have inputs := (inputS.trans vs.source).trans
    ((congrArg (· + 24#64) (expandSavePublicSP (same.regs 2#5 (by decide)))).trans (inputT.trans vt.source).symm)
  obtain ⟨_, shaS, shaT, c1⟩ := seedWrapper_sailTracePublic_count ps.sha pt.sha is.callInputs it.callInputs
    (rs.preserved setupS.permissions) (rt.preserved setupT.permissions) called inputs
  have afterS := setupS.append shaS
  have afterT := setupT.append shaT
  have fs := seedWrapper_abi (expandSeedHashEntry s) seedS is.callInputs is.shaFrame
  have ft := seedWrapper_abi (expandSeedHashEntry t) seedT it.callInputs it.shaFrame
  have savedPC : (expandSave s).pc = (expandSave t).pc :=
    ((Crypto.Poly1305.RISCV64.caller_enter_execution s 64).2.1).trans
      ((congrArg (· + 28#64) same.pc).trans ((Crypto.Poly1305.RISCV64.caller_enter_execution t 64).2.1).symm)
  have restoreStack (u : CPU) (seed : Vector UInt8 32) (inv : ExpandInvocation u seed) :
      (expandAfterHash u).reg 2#5 = (expandSeedHashEntry u).reg 2#5 := by
    unfold expandAfterHash Crypto.SHA512Block.RISCV64.seedWrapperReturned Crypto.SHA512Block.RISCV64.seedWrapperReturning
    rw [Crypto.Poly1305.RISCV64.caller_return_stack, (seedFinalizeStatus_effect _).2.1,
      wrapperInner_stack _ seed inv.callInputs, Crypto.Poly1305.RISCV64.reservedStack, BitVec.sub_add_cancel]
  have pruneState : PublicFlow pruneInputs (expandAfterHash s) (expandAfterHash t) := by
    refine ⟨(fs.1.trans vs.link).trans ((congrArg (· + 50#64) savedPC).trans (ft.1.trans vt.link).symm), ?_⟩
    intro r h
    simp only [pruneInputs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact (restoreStack s seedS is).trans ((called.regs 2#5 (by decide)).trans (restoreStack t seedT it).symm)
    · exact ((fs.2 ⟨1, by decide⟩).trans vs.savedDst).trans
        ((vs.dest.symm.trans ((called.regs 11#5 (by decide)).trans vt.dest)).trans
          ((ft.2 ⟨1, by decide⟩).trans vt.savedDst).symm)
  obtain ⟨_, pruneS, pruneT, c2⟩ := expandPruneTrace_count ps.afterHash pt.afterHash
    (rs.preserved afterS.permissions) (rt.preserved afterT.permissions) pruneState
  refine ⟨_, afterS.append pruneS, afterT.append pruneT, ?_⟩
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem expand_sailTracePublic {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : ExpandPlacement s) (pt : ExpandPlacement t)
    (is : ExpandInvocation s seedS) (it : ExpandInvocation t seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (expandReturned s) ∧ BorrowedSailTrace b.protected t es (expandReturned t) := by
  obtain ⟨es, a, b, _⟩ := expand_sailTracePublic_count ps pt is it rs rt same
  exact ⟨es, a, b⟩

end Crypto.Ed25519.PublicKey.RISCV64
