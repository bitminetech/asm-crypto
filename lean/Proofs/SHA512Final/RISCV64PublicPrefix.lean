import Proofs.SHA512Final.RISCV64Selection
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalPrefixTrace

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (PaddedPlacement padBlock_sailTracePublic)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count
  observePolyCode observeAppend observePoly_eq observePolyCode_length borrowedSegment_observed)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure PublicEntry (s t : CPU) (x y : Input) : Prop where
  count : x.count = y.count
  stack : s.reg 2#5 = t.reg 2#5
  context : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5

private def savedRegs : List Reg := [0, 2, 10, 11]
private def afterSave := (publicPath (callerEnter 0) savedRegs).getD []

set_option maxRecDepth 16384 in
theorem save_matched {base s t x y a b} (left : Entry base s x) (right : Entry base t y)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    ∃ events, BorrowedSailTrace a.protected s events (seedFinalizeEntered s) ∧
      BorrowedSailTrace b.protected t events (seedFinalizeEntered t) ∧
      PublicFlow savedRegs (seedFinalizeEntered s) (seedFinalizeEntered t) ∧ events.length ≤ 20 := by
  have before : PublicFlow savedRegs s t := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r h
    simp only [savedRegs, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (reg_zero s).trans (reg_zero t).symm
    · exact pub.stack
    · exact pub.context
    · exact pub.output
  have flow : publicPath (callerEnter 0) savedRegs = some afterSave := by decide +kernel
  obtain ⟨_, ranS, ranT, matched, cost⟩ := borrowedSegment_matchedPublic_count (saveAccess left) (saveAccess right)
     rs rt seedFinalize_frame_checked.1 seedFinalize_frame_checked.2 seedFinalizeFrame_decode flow before
  have subset : ∀ r, r ∈ savedRegs → r ∈ afterSave := by decide +kernel
  exact ⟨_, ranS, ranT, ⟨matched.pc, fun r h => matched.regs r (subset r h)⟩,
    cost ▸ (by decide +kernel)⟩

set_option maxRecDepth 16384 in
noncomputable def padding_placement {base s input} (entry : PaddingEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    PaddedPlacement (seedFinalizeEntered s) input.count where
  mark := markerAccess entry.toMarkerEntry scope permissions
  zero := by
    have same : 128 - (input.count.toNat % 128 + 1) = 127 - input.count.toNat % 128 := by omega
    exact same ▸ finalZeroPad_fromMemory (padding_memory entry scope permissions)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem padded_matched {base s t x y a b} (left : PaddingEntry base s x) (right : PaddingEntry base t y)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    ∃ events, BorrowedSailTrace a.protected s events (padDone s x) ∧
      BorrowedSailTrace b.protected t events (padDone t y) ∧
      PublicFlow [0, 2, 8, 9, 18] (padDone s x) (padDone t y) ∧ events.length ≤ 4116 := by
  obtain ⟨_, savedA, savedB, same, prior⟩ := save_matched left.toEntry right.toEntry rs rt pub
  let placeB := Eq.mp (congrArg (PaddedPlacement (seedFinalizeEntered t)) pub.count.symm) (padding_placement right b rt)
  obtain ⟨_, padA, padB, flow, cost⟩ := padBlock_sailTracePublic x.count (padding_placement left a rs) placeB
    (rs.preserved savedA.permissions) (rt.preserved savedB.permissions) same
    (marker_count left.toMarkerEntry) ((marker_count right.toMarkerEntry).trans pub.count.symm)
  have sameA : Crypto.SHA512OneShot.RISCV64.padBlock (seedFinalizeEntered s) (x.count.toNat % 128) = padDone s x := rfl
  have sameB : Crypto.SHA512OneShot.RISCV64.padBlock (seedFinalizeEntered t) (x.count.toNat % 128) = padDone t y :=
    congrArg (fun n : Addr => Crypto.SHA512OneShot.RISCV64.padBlock (seedFinalizeEntered t) (n.toNat % 128)) pub.count
  have both := Eq.mp (congrArg₂ (PublicFlow [0, 2, 8, 9, 18]) sameA sameB) flow
  have first := savedA.append (sameA ▸ padA)
  have second := savedB.append (sameB ▸ padB)
  exact ⟨_, first, second, both, by simp only [List.length_append]; omega⟩

private def selectionRegs : List Reg := [0, 2, 8, 9, 18]
private def choosePrefix := chooseShortCode.dropLast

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
theorem selected_matched {base s t x y a b} (left : PaddingEntry base s x) (right : PaddingEntry base t y)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    ∃ events, BorrowedSailTrace a.protected s events (chosen s x) ∧
      BorrowedSailTrace b.protected t events (chosen t y) ∧ events.length ≤ 4120 := by
  obtain ⟨_, pastA, pastB, same, prior⟩ := padded_matched left right rs rt pub
  have first := borrowedSegment_observed (choose_padding left a rs) chooseShort_checked.1 chooseShort_checked.2
    chooseShort_bound (rs.preserved pastA.permissions)
  have second := borrowedSegment_observed (choose_padding right b rt) chooseShort_checked.1 chooseShort_checked.2
    chooseShort_bound (rt.preserved pastB.permissions)
  have observed := selectionEvents same
  refine ⟨_, pastA.append first, pastB.append (observed.symm ▸ second), ?_⟩
  simp only [List.length_append, observePolyCode_length]
  have budget : chooseShortCode.length ≤ 4 := by decide +kernel
  omega

end Crypto.SHA512Final.RISCV64
