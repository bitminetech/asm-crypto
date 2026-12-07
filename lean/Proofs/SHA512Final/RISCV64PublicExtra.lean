import Proofs.SHA512Final.RISCV64PublicPrefix
import Proofs.SHA512Final.RISCV64Clear
import Proofs.SHA512OneShot.RISCV64FinalClearSail

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath execute_keeps_register)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)
open Crypto.SHA512OneShot.RISCV64 (ClearPlacement clearSecondBlock_sail)

private def publicExtra : List Reg := [0, 2, 8, 9, 18]
private def buffersKnown := (publicPath passBuffersCode publicExtra).getD []
private def dispatchKnown := (publicPath extraDispatchCode buffersKnown).getD []

private theorem extraCall_keeps (s : CPU) (r : Reg)
    (before : passBuffersCode.all (fun op => !(op.target == some r)) = true)
    (after : extraDispatchCode.all (fun op => !(op.target == some r)) = true) :
    (extraEntry s).reg r = s.reg r :=
  (execute_keeps_register extraDispatchCode (extraBuffers s) r after).trans
    (execute_keeps_register passBuffersCode s r before)

private theorem extraReturnFlow {s t : CPU} (a : ExtraPlacement s) (b : ExtraPlacement t)
    (input : PublicFlow publicExtra s t) (flow : PublicFlow dispatchKnown (extraEntry s) (extraEntry t)) :
    PublicFlow publicExtra (extraReturned s) (extraReturned t) := by
  have x := a.compressor.abi
  have y := b.compressor.abi
  have link (u : CPU) : (extraEntry u).reg 1#5 = u.pc + 14#64 :=
    ((extraDispatch_effect (extraBuffers u)).2.1).trans
      ((congrArg (· + 8#64) (passBuffers_effect u).1).trans (by rw [BitVec.add_assoc]; rfl))
  have sameLink := (link s).trans ((congrArg (· + 14#64) input.pc).trans (link t).symm)
  refine ⟨x.pc.trans (sameLink.trans y.pc.symm), ?_⟩
  intro r h
  simp only [publicExtra, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((flow.regs 2#5 (by decide +kernel)).trans y.stack.symm)
  · exact (x.saved 1).trans ((extraCall_keeps s 8#5 (by decide +kernel) (by decide +kernel)).trans
      ((input.regs 8#5 (by decide)).trans ((extraCall_keeps t 8#5 (by decide +kernel) (by decide +kernel)).symm.trans
        (y.saved 1).symm)))
  · exact (x.saved 2).trans ((extraCall_keeps s 9#5 (by decide +kernel) (by decide +kernel)).trans
      ((input.regs 9#5 (by decide)).trans ((extraCall_keeps t 9#5 (by decide +kernel) (by decide +kernel)).symm.trans
        (y.saved 2).symm)))
  · exact (x.saved 3).trans ((extraCall_keeps s 18#5 (by decide +kernel) (by decide +kernel)).trans
      ((input.regs 18#5 (by decide)).trans ((extraCall_keeps t 18#5 (by decide +kernel) (by decide +kernel)).symm.trans
        (y.saved 3).symm)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem extraMatched {s t : CPU} {sa sb : BorrowScope}
    (a : ExtraPlacement s) (b : ExtraPlacement t)
    (ra : ScopedPermissions sa s.mem) (rb : ScopedPermissions sb t.mem)
    (same : PublicFlow publicExtra s t) :
    ∃ events,
      BorrowedSailTrace sa.protected s events (extraCleared s) ∧
      BorrowedSailTrace sb.protected t events (extraCleared t) ∧ events.length ≤ 16528 := by
  have argFlow : publicPath passBuffersCode publicExtra = some buffersKnown := by decide +kernel
  obtain ⟨_, argsA, argsB, known, argCount⟩ := borrowedSegment_matchedPublic_count a.buffers b.buffers ra rb
    extraBuffers_checked.1 extraBuffers_checked.2 extraBuffers_decode argFlow same
  have dispatchFlow : publicPath extraDispatchCode buffersKnown = some dispatchKnown := by decide +kernel
  obtain ⟨_, callA, callB, matching, callCount⟩ := borrowedSegment_matchedPublic_count a.dispatch b.dispatch
    (ra.preserved argsA.permissions) (rb.preserved argsB.permissions)
    extraDispatch_checked.1 extraDispatch_checked.2 extraDispatch_decode dispatchFlow known
  have frontA := argsA.append callA
  have frontB := argsB.append callB
  have subset : ∀ r : Reg, r ∈ ([0, 2, 10, 11, 12] : List Reg) → r ∈ dispatchKnown := by decide +kernel
  obtain ⟨_, ranA, ranB, cost⟩ := a.compressor.publicTrace b.compressor
    (ra.preserved frontA.permissions) (rb.preserved frontB.permissions)
    ⟨matching.pc, fun r h => matching.regs r (subset r h)⟩
  have throughA := frontA.append ranA
  have throughB := frontB.append ranB
  have cleanA : ClearPlacement 14 (clearStart s) := ⟨a.zero⟩
  have cleanB : ClearPlacement 14 (clearStart t) := ⟨b.zero⟩
  obtain ⟨_, clearedA, clearedB, clearCount⟩ := clearSecondBlock_sail a.clear b.clear cleanA cleanB
    (ra.preserved throughA.permissions) (rb.preserved throughB.permissions) (extraReturnFlow a b same matching)
  refine ⟨_, throughA.append clearedA, throughB.append clearedB, ?_⟩
  simp only [List.length_append, argCount, callCount]
  have bound : passBuffersCode.length + extraDispatchCode.length +
      (16400 * (1#64).toNat + 64) + 58 ≤ 16528 := by decide +kernel
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem length_matched {base s t x y a b}
    (left : BorrowEntry base s x) (right : BorrowEntry base t y)
    (ra : ScopedPermissions a s.mem) (rb : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    ∃ events,
      BorrowedSailTrace a.protected s events (lengthReady s x) ∧
      BorrowedSailTrace b.protected t events (lengthReady t y) ∧ events.length ≤ 20648 := by
  obtain ⟨_, beforeA, beforeB, prefixCost⟩ := selected_matched left.toPaddingEntry right.toPaddingEntry ra rb pub
  have tail := congrArg (fun n : Addr => n.toNat % 128) pub.count
  by_cases short : x.count.toNat % 128 < 112
  · have second : y.count.toNat % 128 < 112 := (congrArg (· < 112) tail).mp short
    exact ⟨_, (show lengthReady s x = chosen s x from if_pos short).symm ▸ beforeA,
      (show lengthReady t y = chosen t y from if_pos second).symm ▸ beforeB, by omega⟩
  · have second : ¬ y.count.toNat % 128 < 112 := fun h => short ((congrArg (· < 112) tail).mpr h)
    have ls := selection_view left.toPaddingEntry
    have rt := selection_view right.toPaddingEntry
    have shared : PublicFlow publicExtra (chosen s x) (chosen t y) := by
      refine ⟨ls.pc.trans ((congrArg (base + ·) (by rw [if_neg short, if_neg second])).trans rt.pc.symm), ?_⟩
      intro r h
      simp only [publicExtra, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · exact ls.stack.trans ((congrArg (· - 112#64) pub.stack).trans rt.stack.symm)
      · exact ls.context.trans (pub.context.trans rt.context.symm)
      · exact ls.digest.trans (pub.output.trans rt.digest.symm)
      · exact ls.buffer.trans ((congrArg (· + 72#64) pub.context).trans rt.buffer.symm)
    obtain ⟨_, clearA, clearB, count⟩ := extraMatched (extra_placement left a ra (Nat.le_of_not_gt short))
      (extra_placement right b rb (Nat.le_of_not_gt second)) (ra.preserved beforeA.permissions)
      (rb.preserved beforeB.permissions) shared
    refine ⟨_, (show lengthReady s x = extraCleared (chosen s x) from if_neg short).symm ▸ beforeA.append clearA,
      (show lengthReady t y = extraCleared (chosen t y) from if_neg second).symm ▸ beforeB.append clearB, ?_⟩
    simp only [List.length_append]
    omega

end Crypto.SHA512Final.RISCV64
