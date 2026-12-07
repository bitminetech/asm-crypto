import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateTrace
import Proofs.SHA512Blocks.RISCV64OrdinarySelectedState
import Proofs.SHA512OneShot.RISCV64PadBlockSail

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (PaddedPlacement padBlock_sailTracePublic)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def savedRegs : List Reg := [0, 2, 10, 11]
private def afterSave := (publicPath (callerEnter 0) savedRegs).getD []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryFinalSavedMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5)
    (offset : a.message.offset = b.message.offset)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (markEntry a) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (markEntry b) ∧
      PublicFlow savedRegs (markEntry a) (markEntry b) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 4480 := by
  obtain ⟨_, pastA, pastB, cost⟩ := ordinaryUpdateMatched a b sp descriptor output offset length
  let doneA := copyReturned a
  let doneB := copyReturned b
  have sameSP := (ordinaryUpdateResult a).stack.trans
    ((congrArg (· - 320#64) sp).trans (ordinaryUpdateResult b).stack.symm)
  have publicBefore : PublicFlow [0, 2] doneA doneB :=
    ⟨(ordinaryUpdateResult a).pc.trans (ordinaryUpdateResult b).pc.symm, by
      intro r h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · exact sameSP⟩
  let x := ordinaryFinalEntry a
  let y := ordinaryFinalEntry b
  have samePC : (arbitraryFinalEntry a.view a.message.bytes.size).pc =
      (arbitraryFinalEntry b.view b.message.bytes.size).pc := x.pc.trans y.pc.symm
  have before : PublicFlow [0, 2, 9] doneA doneB := by
    refine ⟨publicBefore.pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact publicBefore.regs _ (by decide)
    · exact publicBefore.regs _ (by decide)
    · exact (ordinaryUpdateKeepsDestinationReturned a).trans (output.trans (ordinaryUpdateKeepsDestinationReturned b).symm)
  let known := (publicPath wrapperFinalArgs [0, 2, 9]).getD []
  have one : publicPath wrapperFinalArgs [0, 2, 9] = some known := by decide +kernel
  obtain ⟨_, calledA, calledB, _, callCount⟩ := borrowedSegment_matchedPublic_count x.args y.args
    (a.scoped.preserved pastA.permissions) (b.scoped.preserved pastB.permissions)
    finalArgsCheck.1 finalArgsCheck.2 finalArgsBound one before
  have enteredA := pastA.append calledA
  have enteredB := pastB.append calledB
  have beforeSave : PublicFlow savedRegs (arbitraryFinalEntry a.view a.message.bytes.size)
      (arbitraryFinalEntry b.view b.message.bytes.size) := by
    refine ⟨samePC, ?_⟩
    intro r h
    simp only [savedRegs, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact x.stack.trans ((congrArg (· - 320#64) sp).trans y.stack.symm)
    · exact x.context.trans ((congrArg (· - 320#64) sp).trans y.context.symm)
    · exact x.digest.trans (output.trans y.digest.symm)
  have saveFlow : publicPath (callerEnter 0) savedRegs = some afterSave := by decide +kernel
  obtain ⟨_, savedA, savedB, known, saveCount⟩ := borrowedSegment_matchedPublic_count (ordinaryFinalSave a)
    (ordinaryFinalSave b) (a.scoped.preserved enteredA.permissions) (b.scoped.preserved enteredB.permissions)
    seedFinalize_frame_checked.1 seedFinalize_frame_checked.2 seedFinalizeFrame_decode saveFlow beforeSave
  have subset : ∀ r, r ∈ savedRegs → r ∈ afterSave := by decide +kernel
  refine ⟨_, enteredA.append savedA, enteredB.append savedB, ⟨known.pc, fun r h => known.regs r (subset r h)⟩, ?_⟩
  simp only [List.length_append, callCount, saveCount]
  have steps : wrapperFinalArgs.length + (callerEnter 0).length ≤ 20 := by decide +kernel
  omega

set_option maxRecDepth 16384 in
private noncomputable def paddingFor {base : Addr} (c : Invocation base) :
    PaddedPlacement (markEntry c) (BitVec.ofNat 64 c.message.bytes.size) where
  mark := ordinaryFinalMark c
  zero := by
    have size : ((BitVec.ofNat 64 c.message.bytes.size).toNat % 128) = c.message.bytes.size % 128 := by
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2 ^ 64)]
    rw [size]
    exact ordinaryPaddingPlacement c

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem ordinaryPaddedMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5)
    (offset : a.message.offset = b.message.offset)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (padDone a) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (padDone b) ∧
      PublicFlow [0, 2, 8, 9, 18] (padDone a) (padDone b) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 8576 := by
  obtain ⟨_, savedA, savedB, same, prior⟩ := ordinaryFinalSavedMatched a b sp descriptor output offset length
  let count := BitVec.ofNat 64 a.message.bytes.size
  have size : count.toNat % 128 = a.message.bytes.size % 128 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2 ^ 64)]
  have countB : BitVec.ofNat 64 b.message.bytes.size = count := congrArg (BitVec.ofNat 64) length.symm
  let placeB := Eq.mp (congrArg (PaddedPlacement (markEntry b)) countB) (paddingFor b)
  obtain ⟨_, padA, padB, flow, cost⟩ := padBlock_sailTracePublic count (paddingFor a) placeB
    (a.scoped.preserved savedA.permissions) (b.scoped.preserved savedB.permissions) same
    (ordinaryFinalCount a) ((ordinaryFinalCount b).trans countB)
  have sameA : Crypto.SHA512OneShot.RISCV64.padBlock (markEntry a) (count.toNat % 128) = padDone a :=
    congrArg (Crypto.SHA512OneShot.RISCV64.padBlock (markEntry a)) size
  have sameB : Crypto.SHA512OneShot.RISCV64.padBlock (markEntry b) (count.toNat % 128) = padDone b :=
    congrArg (Crypto.SHA512OneShot.RISCV64.padBlock (markEntry b)) (size.trans (congrArg (· % 128) length))
  have both := Eq.mp (congrArg₂ (PublicFlow [0, 2, 8, 9, 18]) sameA sameB) flow
  have left := savedA.append (sameA ▸ padA)
  have right := savedB.append (sameB ▸ padB)
  exact ⟨_, left, right, both, by simp only [List.length_append]; omega⟩

private def selectionRegs : List Reg := [0, 2, 8, 9, 18]
private def choosePrefix := chooseShortCode.dropLast

open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observeAppend observePoly_eq observePolyCode_length
  borrowedSegment_observed)
open Crypto.RISCV64 (Access)

private theorem selectionEvents {s t : CPU} (same : PublicFlow selectionRegs s t) :
    observePolyCode chooseShortCode s = observePolyCode chooseShortCode t := by
  have shape : chooseShortCode = choosePrefix ++ [Crypto.SHA512Block.RISCV64.scalar (.branch .ltu 5 6 38#64) 4] := by
    decide +kernel
  have checked : (publicPath choosePrefix selectionRegs).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨events, states⟩ := public_path flow same
  have common := (observePoly_eq choosePrefix s).trans (events.trans (observePoly_eq choosePrefix t).symm)
  have tail (u : CPU) : observePolyCode [Crypto.SHA512Block.RISCV64.scalar (.branch .ltu 5 6 38#64) 4] u =
      [[Access.fetch u.pc 4]] := rfl
  rw [shape, observeAppend, observeAppend, common, tail, tail, states.pc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinarySelectedMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5)
    (offset : a.message.offset = b.message.offset)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (chosenState a) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (chosenState b) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 8580 := by
  obtain ⟨_, pastA, pastB, same, prior⟩ := ordinaryPaddedMatched a b sp descriptor output offset length
  have left := borrowedSegment_observed (ordinaryChoosePadding a) chooseShort_checked.1 chooseShort_checked.2
    chooseShort_bound (a.scoped.preserved pastA.permissions)
  have right := borrowedSegment_observed (ordinaryChoosePadding b) chooseShort_checked.1 chooseShort_checked.2
    chooseShort_bound (b.scoped.preserved pastB.permissions)
  have observed := selectionEvents same
  refine ⟨_, pastA.append left, pastB.append (observed.symm ▸ right), ?_⟩
  simp only [List.length_append, observePolyCode_length]
  have budget : chooseShortCode.length ≤ 4 := by decide +kernel
  omega

end Crypto.SHA512Blocks.RISCV64.Caller
