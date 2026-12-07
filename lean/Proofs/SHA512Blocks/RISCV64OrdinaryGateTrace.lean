import Proofs.SHA512Blocks.RISCV64OrdinaryWrapperTrace
import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateGate

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count borrowedSegment_observed
  observePolyCode observePolyCode_length observeAppend observePoly_eq)

private def updateEntryPublic : List Reg := [0, 2, 10, 11]
private def savedPublic := (publicPath (callerEnter 0) updateEntryPublic).getD []
private def gatePublic : List Reg := [0, 18]

private theorem updateFlow {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5) (d : a.view.reg 10#5 = b.view.reg 10#5) :
    PublicFlow updateEntryPublic (updateEntry a.view) (updateEntry b.view) := by
  have x := ordinaryUpdateCursor a
  have y := ordinaryUpdateCursor b
  have sameStack := x.2.2.1.trans ((congrArg (· - 320#64) sp).trans y.2.2.1.symm)
  refine ⟨x.1.trans y.1.symm, ?_⟩
  intro r member
  simp only [updateEntryPublic, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact sameStack
  · exact x.2.2.2.1.trans ((congrArg (· - 320#64) sp).trans y.2.2.2.1.symm)
  · exact x.2.2.2.2.trans (d.trans y.2.2.2.2.symm)

private theorem descriptorObserved {s t : CPU} (same : PublicFlow updateEntryPublic s t) :
    observePolyCode updateDescriptorCode s = observePolyCode updateDescriptorCode t := by
  let code := seedUpdateInitial.take 8
  let branch := Crypto.SHA512Block.RISCV64.scalar (.branch .eq 19 0 82#64) 4
  have defined : (publicPath code updateEntryPublic).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, after⟩ := public_path flow same
  have front := (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)
  have last (u : CPU) : observePolyCode [branch] u = [[Access.fetch u.pc 4]] := rfl
  change observePolyCode (code ++ [branch]) s = observePolyCode (code ++ [branch]) t
  rw [observeAppend, observeAppend, front, last, last, after.pc]

private theorem gateObserved {s t : CPU} (same : PublicFlow gatePublic s t) :
    observePolyCode skipBlocksCode s = observePolyCode skipBlocksCode t := by
  let code := seedUpdateCheckBlocks.take 1
  let branch := Crypto.SHA512Block.RISCV64.scalar (.branch .eq 12 0 20#64) 2
  have defined : (publicPath code gatePublic).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, after⟩ := public_path flow same
  have front := (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)
  have last (u : CPU) : observePolyCode [branch] u = [[Access.fetch u.pc 2]] := rfl
  change observePolyCode (code ++ [branch]) s = observePolyCode (code ++ [branch]) t
  rw [observeAppend, observeAppend, front, last, last, after.pc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2700000 in
theorem ordinaryGateMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5) (output : a.view.reg 11#5 = b.view.reg 11#5)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (gated (updateEntry a.view)) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (gated (updateEntry b.view)) ∧
      events.length ≤ 240 := by
  obtain ⟨_, beginA, beginB, nBegin⟩ := ordinaryEnteredMatched a b sp descriptor output
  have saveFlow : publicPath (callerEnter 0) updateEntryPublic = some savedPublic := by decide +kernel
  obtain ⟨_, saveA, saveB, saved, nSave⟩ := borrowedSegment_matchedPublic_count (ordinaryUpdateSave a) (ordinaryUpdateSave b)
    (a.scoped.preserved beginA.permissions) (b.scoped.preserved beginB.permissions)
    save_checked.1 save_checked.2 seedUpdateSave_decode saveFlow (updateFlow a b sp descriptor)
  have flow : PublicFlow updateEntryPublic a.updateSaved b.updateSaved :=
    ⟨saved.pc, fun r h => saved.regs r ((by decide +kernel : ∀ r : Reg, r ∈ updateEntryPublic → r ∈ savedPublic) r h)⟩
  have pathA := beginA.append saveA
  have pathB := beginB.append saveB
  let events := observePolyCode updateDescriptorCode a.updateSaved
  have descA := borrowedSegment_observed (ordinaryUpdateDescriptor a) updateDescriptorChecked.1 updateDescriptorChecked.2
    updateDescriptorBound (a.scoped.preserved pathA.permissions)
  have descB : BorrowedSailTrace b.memory.scope.protected b.updateSaved events (described (updateEntry b.view)) := by
    change BorrowedSailTrace _ _ (observePolyCode updateDescriptorCode a.updateSaved) _
    rw [descriptorObserved flow]
    exact borrowedSegment_observed (ordinaryUpdateDescriptor b) updateDescriptorChecked.1 updateDescriptorChecked.2
      updateDescriptorBound (b.scoped.preserved pathB.permissions)
  have effectA := descriptorEffect a.updateSaved _ (ordinarySavedCount a) (ordinarySavedEncoding a).count
  have effectB := descriptorEffect b.updateSaved _ (ordinarySavedCount b) (ordinarySavedEncoding b).count
  have gateSame : PublicFlow gatePublic (described (updateEntry a.view)) (described (updateEntry b.view)) := by
    refine ⟨effectA.2.2.2.2.1.trans ((congrArg (· + 110#64) saved.pc).trans effectB.2.2.2.2.1.symm), ?_⟩
    intro r member
    simp only [gatePublic, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact effectA.1.trans ((congrArg (BitVec.ofNat 64) length).trans effectB.1.symm)
  have withDescA := pathA.append descA
  have withDescB := pathB.append descB
  have gateA := borrowedSegment_observed (ordinaryUpdateGate a) skipBlocksChecked.1 skipBlocksChecked.2
    skipBlocksBound (a.scoped.preserved withDescA.permissions)
  have gateB : BorrowedSailTrace b.memory.scope.protected (described (updateEntry b.view))
      (observePolyCode skipBlocksCode (described (updateEntry a.view))) (gated (updateEntry b.view)) := by
    rw [gateObserved gateSame]
    exact borrowedSegment_observed (ordinaryUpdateGate b) skipBlocksChecked.1 skipBlocksChecked.2
      skipBlocksBound (b.scoped.preserved withDescB.permissions)
  have nGate := observePolyCode_length skipBlocksCode (described (updateEntry a.view))
  refine ⟨_, withDescA.append gateA, withDescB.append gateB, ?_⟩
  have traceLength := observePolyCode_length updateDescriptorCode a.updateSaved
  have short : (callerEnter 0).length + updateDescriptorCode.length + skipBlocksCode.length ≤ 40 := by decide +kernel
  simp only [List.length_append, nSave, traceLength, nGate]
  omega

end Crypto.SHA512Blocks.RISCV64.Caller
