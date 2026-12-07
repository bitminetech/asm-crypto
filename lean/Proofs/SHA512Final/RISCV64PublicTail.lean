import Proofs.SHA512Final.RISCV64PublicExtra
import Proofs.SHA512Final.RISCV64Return
import Proofs.SHA512Blocks.RISCV64OrdinaryLastTrace

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeLength_sailTracePublic)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count
  borrowedSegment_observed scalarReturn_observedPublic observePolyCode_length)

private def lengthRegs : List Reg := [0, 2, 8, 9, 18]
private def argumentsKnown := (publicPath passBuffersCode lengthRegs).getD []
private def dispatchedKnown := (publicPath shortCallCode argumentsKnown).getD []

private theorem lengthFlow {base s t x y a b}
    (left : BorrowEntry base s x) (right : BorrowEntry base t y)
    (ra : ScopedPermissions a s.mem) (rb : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    PublicFlow lengthRegs (lengthReady s x) (lengthReady t y) := by
  have x := length_geometry left a ra
  have y := length_geometry right b rb
  refine ⟨x.pc.trans y.pc.symm, ?_⟩
  intro r h
  simp only [lengthRegs, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((congrArg (· - 112#64) pub.stack).trans y.stack.symm)
  · exact x.context.trans (pub.context.trans y.context.symm)
  · exact x.output.trans (pub.output.trans y.output.symm)
  · exact x.buffer.trans ((congrArg (fun p : Addr => p + 72#64) pub.context).trans y.buffer.symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3400000 in
theorem last_matched {base s t x y a b}
    (left : BorrowEntry base s x) (right : BorrowEntry base t y)
    (ra : ScopedPermissions a s.mem) (rb : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    ∃ events, BorrowedSailTrace a.protected s events (lastReturned (lengthReady s x)) ∧
      BorrowedSailTrace b.protected t events (lastReturned (lengthReady t y)) ∧ events.length ≤ 37918 := by
  obtain ⟨_, beforeA, beforeB, prior⟩ := length_matched left right ra rb pub
  obtain ⟨_, wroteA, wroteB, known, lengthCost⟩ := writeLength_sailTracePublic (length_placement left a ra)
    (length_placement right b rb) (ra.preserved beforeA.permissions) (rb.preserved beforeB.permissions)
    (lengthFlow left right ra rb pub) _ _ rfl rfl
  have eqA := (sealedLength_written (lengthReady s x)).symm
  have eqB := (sealedLength_written (lengthReady t y)).symm
  have atA := beforeA.append (eqA ▸ wroteA)
  have atB := beforeB.append (eqB ▸ wroteB)
  have common := Eq.mp (congrArg₂ (PublicFlow lengthRegs) eqA eqB) known
  let dx := last_dispatch left a ra
  let dy := last_dispatch right b rb
  have argsFlow : publicPath passBuffersCode lengthRegs = some argumentsKnown := by decide +kernel
  obtain ⟨_, argsA, argsB, ready, argsCost⟩ := borrowedSegment_matchedPublic_count
    dx.buffers dy.buffers (ra.preserved atA.permissions) (rb.preserved atB.permissions)
    passBuffersCheck.1 passBuffersCheck.2 passBuffersBound argsFlow common
  have argsPathA := atA.append argsA
  have argsPathB := atB.append argsB
  have branchFlow : publicPath shortCallCode argumentsKnown = some dispatchedKnown := by decide +kernel
  obtain ⟨_, callA, callB, dispatched, callCost⟩ := borrowedSegment_matchedPublic_count
    dx.call dy.call (ra.preserved argsPathA.permissions) (rb.preserved argsPathB.permissions)
    shortCall_checked.1 shortCall_checked.2 shortCall_decode branchFlow ready
  have callPathA := argsPathA.append callA
  have callPathB := argsPathB.append callB
  have subset : ∀ r : Reg, r ∈ ([0, 2, 10, 11, 12] : List Reg) → r ∈ dispatchedKnown := by decide +kernel
  obtain ⟨_, ranA, ranB, blockCost⟩ := (last_borrow left a ra).publicTrace (last_borrow right b rb)
    (ra.preserved callPathA.permissions) (rb.preserved callPathB.permissions)
    ⟨dispatched.pc, fun r h => dispatched.regs r (subset r h)⟩
  refine ⟨_, callPathA.append ranA, callPathB.append ranB, ?_⟩
  simp only [List.length_append, argsCost, callCost]
  have steps : passBuffersCode.length + shortCallCode.length + 16400 * (1#64).toNat + 64 ≤ 16470 := by
    decide +kernel
  omega

private theorem digestFlow {base s t x y a b}
    (left : DigestEntry base s x) (right : DigestEntry base t y)
    (ra : ScopedPermissions a s.mem) (rb : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    PublicFlow [0, 2, 5, 8, 9] (lastDigest (lengthReady s x)) (lastDigest (lengthReady t y)) := by
  have x := digest_geometry left.toBorrowEntry a ra
  have y := digest_geometry right.toBorrowEntry b rb
  refine ⟨x.pc.trans y.pc.symm, ?_⟩
  intro r h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((congrArg (· - 112#64) pub.stack).trans y.stack.symm)
  · exact x.index.trans y.index.symm
  · exact x.hash.trans (pub.context.trans y.hash.symm)
  · exact x.output.trans (pub.output.trans y.output.symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3400000 in
theorem final_matched {base s t x y a b}
    (left : DigestEntry base s x) (right : DigestEntry base t y)
    (ra : ScopedPermissions a s.mem) (rb : ScopedPermissions b t.mem) (pub : PublicEntry s t x y) :
    ∃ events, BorrowedSailTrace a.protected s events (done s x) ∧
      BorrowedSailTrace b.protected t events (done t y) ∧ events.length ≤ 40500 := by
  obtain ⟨_, beforeA, beforeB, prior⟩ := last_matched left.toBorrowEntry right.toBorrowEntry ra rb pub
  let known := (publicPath resetIndexCode [0]).getD []
  have resetFlow : publicPath resetIndexCode [0] = some known := by decide +kernel
  have same : PublicFlow [0] (lastReturned (lengthReady s x)) (lastReturned (lengthReady t y)) :=
    ⟨(last_return_pc left.toBorrowEntry a ra).trans (last_return_pc right.toBorrowEntry b rb).symm, by
      intro r h
      have hz : r = 0 := List.mem_singleton.mp h
      subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm⟩
  obtain ⟨_, resetA, resetB, _, resetCost⟩ := borrowedSegment_matchedPublic_count
    (digest_reset left.toBorrowEntry a ra) (digest_reset right.toBorrowEntry b rb) (ra.preserved beforeA.permissions)
    (rb.preserved beforeB.permissions) resetIndexCheck.1 resetIndexCheck.2 resetIndexBound resetFlow same
  have openedA := beforeA.append resetA
  have openedB := beforeB.append resetB
  obtain ⟨_, emitA, emitB, emitted, emitCost⟩ := emitDigest_sailTracePublic_count
    (ordinaryDigest_fromMemory (digest_memory left a ra)).1 (ordinaryDigest_fromMemory (digest_memory right b rb)).1
    (ra.preserved openedA.permissions) (rb.preserved openedB.permissions) (digestFlow left right ra rb pub) 8 (by decide)
  have bodyA := openedA.append emitA
  have bodyB := openedB.append emitB
  let statusRegs := (publicPath seedFinalizeStatus [0, 2]).getD []
  have statusFlow : publicPath seedFinalizeStatus [0, 2] = some statusRegs := by decide +kernel
  have project : ∀ r : Reg, r ∈ ([0, 2] : List Reg) → r ∈ ([0, 2, 5, 8, 9] : List Reg) := by decide +kernel
  obtain ⟨_, statusA, statusB, statusSame, statusCost⟩ := borrowedSegment_matchedPublic_count
    (status_placement left a ra) (status_placement right b rb) (ra.preserved bodyA.permissions)
    (rb.preserved bodyB.permissions) seedFinalize_status_checked.1 seedFinalize_status_checked.2
    seedFinalizeStatus_decode statusFlow ⟨emitted.pc, fun r h => emitted.regs r (project r h)⟩
  have small : ∀ r : Reg, r ∈ ([0, 2] : List Reg) → r ∈ statusRegs := by decide +kernel
  have statusCommon : PublicFlow [0, 2] (statusSite s x) (statusSite t y) :=
    ⟨statusSame.pc, fun r h => statusSame.regs r (small r h)⟩
  have shape : (callerLeave 0).dropLast ++ [Crypto.SHA512Block.RISCV64.scalar .ret 2] = callerLeave 0 := by
    decide +kernel
  have knownLeave : (publicPath (callerLeave 0).dropLast [0, 2]).isSome = true := by decide +kernel
  have events := scalarReturn_observedPublic statusCommon knownLeave
  rw [shape] at events
  have tailA := bodyA.append statusA
  have tailB := bodyB.append statusB
  have retA := borrowedSegment_observed (ordinaryFinalReturn_fromMemory (return_memory left a ra))
    seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode (ra.preserved tailA.permissions)
  have retB := borrowedSegment_observed (ordinaryFinalReturn_fromMemory (return_memory right b rb))
    seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode (rb.preserved tailB.permissions)
  refine ⟨_, tailA.append retA, tailB.append (events.symm ▸ retB), ?_⟩
  simp only [List.length_append, observePolyCode_length, resetCost, statusCost]
  have budget : resetIndexCode.length + seedFinalizeStatus.length + (callerLeave 0).length ≤ 18 := by decide +kernel
  omega

end Crypto.SHA512Final.RISCV64
