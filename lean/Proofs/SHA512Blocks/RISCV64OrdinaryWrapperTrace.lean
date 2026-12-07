import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateEntry
import Proofs.SHA512Block.RISCV64SeedInitPublicTrace

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (callerEnter execute PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def entryPublic : List Reg := [0, 2, 10, 11]
private def framePublic := (publicPath (callerEnter 208) entryPublic).getD []
private def callPublic := (publicPath seedWrapperInit framePublic).getD []
private def initializedPublic : List Reg := [0, 2, 8, 9]
private def updatePublic := (publicPath seedWrapperUpdate initializedPublic).getD []

private theorem initialFlow {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5) (output : a.view.reg 11#5 = b.view.reg 11#5) :
    PublicFlow entryPublic a.view b.view := by
  refine ⟨a.caller.pc.trans b.caller.pc.symm, fun r h => ?_⟩
  simp only [entryPublic, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact sp
  · exact descriptor
  · exact output

private theorem initializedFlow {base : Addr} (a b : Invocation base)
    (same : PublicFlow callPublic (initEntry a.view) (initEntry b.view))
    (link : (initEntry a.view).reg 1#5 = (initEntry b.view).reg 1#5) :
    PublicFlow initializedPublic (initialized a.view) (initialized b.view) := by
  have effectA := seedInitCall_result (initEntry a.view) (wrapperInitSail_fromCaller a).data
  have effectB := seedInitCall_result (initEntry b.view) (wrapperInitSail_fromCaller b).data
  refine ⟨effectA.returns.trans (link.trans effectB.returns.symm), fun r h => ?_⟩
  simp only [initializedPublic, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact (effectA.kept 2#5 (by decide) (by decide)).trans
      ((same.regs 2#5 (by decide +kernel)).trans (effectB.kept 2#5 (by decide) (by decide)).symm)
  · exact (effectA.kept 8#5 (by decide) (by decide)).trans
      ((same.regs 8#5 (by decide +kernel)).trans (effectB.kept 8#5 (by decide) (by decide)).symm)
  · exact (effectA.kept 9#5 (by decide) (by decide)).trans
      ((same.regs 9#5 (by decide +kernel)).trans (effectB.kept 9#5 (by decide) (by decide)).symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem ordinaryEnteredMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5) (output : a.view.reg 11#5 = b.view.reg 11#5) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (updateEntry a.view) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (updateEntry b.view) ∧
      events.length ≤ 200 := by
  let pa := wrapperInitSail_fromCaller a
  let pb := wrapperInitSail_fromCaller b
  have firstFlow : publicPath (callerEnter 208) entryPublic = some framePublic := by decide +kernel
  obtain ⟨_, frameA, frameB, afterFrame, nFrame⟩ := borrowedSegment_matchedPublic_count pa.save pb.save a.scoped b.scoped
    seedWrapper_save_checked.1 seedWrapper_save_checked.2 seedWrapperSave_decode firstFlow
    (initialFlow a b sp descriptor output)
  have nextFlow : publicPath seedWrapperInit framePublic = some callPublic := by decide +kernel
  obtain ⟨_, argsA, argsB, afterArgs, nArgs⟩ := borrowedSegment_matchedPublic_count pa.args pb.args
    (a.scoped.preserved frameA.permissions) (b.scoped.preserved frameB.permissions)
    seedWrapper_initArgs_checked.1 seedWrapper_initArgs_checked.2 seedWrapperInitArgs_decode nextFlow afterFrame
  have enterA := frameA.append argsA
  have enterB := frameB.append argsB
  have linkA := (seedWrapperInit_effect (wrapperEntered a.view)).1.ra
  have linkB := (seedWrapperInit_effect (wrapperEntered b.view)).1.ra
  have link : (initEntry a.view).reg 1#5 = (initEntry b.view).reg 1#5 :=
    linkA.trans ((congrArg (· + 10#64) afterFrame.pc).trans linkB.symm)
  have publicInit : PublicFlow [0, 1, 10] (initEntry a.view) (initEntry b.view) := by
    refine ⟨afterArgs.pc, fun r h => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact link
    · exact afterArgs.regs 10#5 (by decide +kernel)
  obtain ⟨_, initA, initB, nInit⟩ := seedInitCall_sailTracePublic_count pa.leaf pb.leaf
    (a.scoped.preserved enterA.permissions) (b.scoped.preserved enterB.permissions) publicInit
  have initOutA := enterA.append initA
  have initOutB := enterB.append initB
  have finishFlow : publicPath seedWrapperUpdate initializedPublic = some updatePublic := by decide +kernel
  obtain ⟨_, callA, callB, _, nCall⟩ := borrowedSegment_matchedPublic_count (ordinaryUpdateArgs a) (ordinaryUpdateArgs b)
    (a.scoped.preserved initOutA.permissions) (b.scoped.preserved initOutB.permissions)
    seedWrapper_updateArgs_checked.1 seedWrapper_updateArgs_checked.2 seedWrapperUpdateArgs_decode finishFlow
    (initializedFlow a b afterArgs link)
  refine ⟨_, initOutA.append callA, initOutB.append callB, ?_⟩
  have front : (callerEnter 208).length + seedWrapperInit.length + seedWrapperUpdate.length ≤ 72 := by decide +kernel
  simp only [List.length_append, nFrame, nArgs, nCall]
  omega

end Crypto.SHA512Blocks.RISCV64.Caller
