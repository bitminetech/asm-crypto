import Proofs.SHA512Blocks.RISCV64OrdinaryExtraTrace
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalReturn
import Proofs.SHA512Block.RISCV64SeedDigestPublicTrace

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeLength_sailTracePublic)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count
  borrowedSegment_observed scalarReturn_observedPublic observePolyCode_length)

private def lengthRegs : List Reg := [0, 2, 8, 9, 18]
private def argumentsKnown := (publicPath passBuffersCode lengthRegs).getD []
private def dispatchedKnown := (publicPath shortCallCode argumentsKnown).getD []

theorem sealedLength_written (s : CPU) : sealedLength s = writeEncodedLength s := by
  unfold sealedLength endianStart encodeDone encodeStart writeEncodedLength
    Crypto.SHA512OneShot.RISCV64.reverseStart Crypto.SHA512OneShot.RISCV64.lengthStart
  rw [← lengthSetupCore_effect]

private theorem lengthFlow {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5) (output : a.view.reg 11#5 = b.view.reg 11#5) :
    PublicFlow lengthRegs (lengthEntry a) (lengthEntry b) := by
  have x := ordinaryLengthGeometry a
  have y := ordinaryLengthGeometry b
  refine ⟨x.pc.trans y.pc.symm, ?_⟩
  intro r h
  simp only [lengthRegs, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((congrArg (· - 432#64) sp).trans y.stack.symm)
  · exact x.context.trans ((congrArg (· - 320#64) sp).trans y.context.symm)
  · exact x.output.trans (output.trans y.output.symm)
  · exact x.buffer.trans ((congrArg (fun p : Addr => p - 320#64 + 72#64) sp).trans y.buffer.symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3400000 in
theorem ordinaryLastMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5) (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5) (offset : a.message.offset = b.message.offset)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (lastReturned (lengthEntry a)) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (lastReturned (lengthEntry b)) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 42378 := by
  obtain ⟨_, beforeA, beforeB, prior⟩ := ordinaryLengthEntryMatched a b sp descriptor output offset length
  obtain ⟨_, wroteA, wroteB, known, lengthCost⟩ := writeLength_sailTracePublic (ordinaryLengthPlacement a)
    (ordinaryLengthPlacement b) (a.scoped.preserved beforeA.permissions) (b.scoped.preserved beforeB.permissions)
    (lengthFlow a b sp output) _ _ rfl rfl
  have eqA := (sealedLength_written (lengthEntry a)).symm
  have eqB := (sealedLength_written (lengthEntry b)).symm
  have atA := beforeA.append (eqA ▸ wroteA)
  have atB := beforeB.append (eqB ▸ wroteB)
  have common := Eq.mp (congrArg₂ (PublicFlow lengthRegs) eqA eqB) known
  let x := ordinaryLastDispatch a
  let y := ordinaryLastDispatch b
  have argsFlow : publicPath passBuffersCode lengthRegs = some argumentsKnown := by decide +kernel
  obtain ⟨_, argsA, argsB, ready, argsCost⟩ := borrowedSegment_matchedPublic_count
    x.buffers y.buffers (a.scoped.preserved atA.permissions) (b.scoped.preserved atB.permissions)
    passBuffersCheck.1 passBuffersCheck.2 passBuffersBound argsFlow common
  have argsPathA := atA.append argsA
  have argsPathB := atB.append argsB
  have branchFlow : publicPath shortCallCode argumentsKnown = some dispatchedKnown := by decide +kernel
  obtain ⟨_, callA, callB, dispatched, callCost⟩ := borrowedSegment_matchedPublic_count
    x.call y.call (a.scoped.preserved argsPathA.permissions) (b.scoped.preserved argsPathB.permissions)
    shortCall_checked.1 shortCall_checked.2 shortCall_decode branchFlow ready
  have callPathA := argsPathA.append callA
  have callPathB := argsPathB.append callB
  have subset : ∀ r : Reg, r ∈ ([0, 2, 10, 11, 12] : List Reg) → r ∈ dispatchedKnown := by decide +kernel
  obtain ⟨_, ranA, ranB, blockCost⟩ := (ordinaryLastSubcall a).publicTrace (ordinaryLastSubcall b)
    (a.scoped.preserved callPathA.permissions) (b.scoped.preserved callPathB.permissions)
    ⟨dispatched.pc, fun r h => dispatched.regs r (subset r h)⟩
  refine ⟨_, callPathA.append ranA, callPathB.append ranB, ?_⟩
  simp only [List.length_append, argsCost, callCost]
  have steps : passBuffersCode.length + shortCallCode.length + 16400 * (1#64).toNat + 64 ≤ 16470 := by
    decide +kernel
  omega

private theorem digestFlow {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5) (output : a.view.reg 11#5 = b.view.reg 11#5) :
    PublicFlow [0, 2, 5, 8, 9] (lastDigest (lengthEntry a)) (lastDigest (lengthEntry b)) := by
  have x := ordinaryDigestGeometry a
  have y := ordinaryDigestGeometry b
  have root : a.memory.frame.base = b.memory.frame.base := congrArg (· - 1184#64) sp
  refine ⟨x.pc.trans y.pc.symm, ?_⟩
  intro r h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((congrArg (· + 752#64) root).trans y.stack.symm)
  · exact x.index.trans y.index.symm
  · exact x.hash.trans ((congrArg (· + 864#64) root).trans y.hash.symm)
  · exact x.output.trans (output.trans y.output.symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3400000 in
theorem ordinaryFinalMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5) (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5) (offset : a.message.offset = b.message.offset)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (execute (callerLeave 0) (ordinaryFinalStatus a)) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (execute (callerLeave 0) (ordinaryFinalStatus b)) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 44956 := by
  obtain ⟨_, beforeA, beforeB, prior⟩ := ordinaryLastMatched a b sp descriptor output offset length
  let known := (publicPath resetIndexCode [0]).getD []
  have resetFlow : publicPath resetIndexCode [0] = some known := by decide +kernel
  have same : PublicFlow [0] (lastReturned (lengthEntry a)) (lastReturned (lengthEntry b)) :=
    ⟨(ordinaryLastReturnPC a).trans (ordinaryLastReturnPC b).symm, by
      intro r h
      have hz : r = 0 := List.mem_singleton.mp h
      subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm⟩
  obtain ⟨_, resetA, resetB, _, resetCost⟩ := borrowedSegment_matchedPublic_count
    (ordinaryDigestReset a) (ordinaryDigestReset b) (a.scoped.preserved beforeA.permissions)
    (b.scoped.preserved beforeB.permissions) resetIndexCheck.1 resetIndexCheck.2 resetIndexBound resetFlow same
  have openedA := beforeA.append resetA
  have openedB := beforeB.append resetB
  obtain ⟨_, emitA, emitB, emitted, emitCost⟩ := emitDigest_sailTracePublic_count
    (ordinaryDigest_fromMemory (ordinaryDigestMemory a)).1 (ordinaryDigest_fromMemory (ordinaryDigestMemory b)).1
    (a.scoped.preserved openedA.permissions) (b.scoped.preserved openedB.permissions) (digestFlow a b sp output) 8 (by decide)
  have bodyA := openedA.append emitA
  have bodyB := openedB.append emitB
  let statusRegs := (publicPath seedFinalizeStatus [0, 2]).getD []
  have statusFlow : publicPath seedFinalizeStatus [0, 2] = some statusRegs := by decide +kernel
  have project : ∀ r : Reg, r ∈ ([0, 2] : List Reg) → r ∈ ([0, 2, 5, 8, 9] : List Reg) := by decide +kernel
  obtain ⟨_, statusA, statusB, statusSame, statusCost⟩ := borrowedSegment_matchedPublic_count
    (ordinaryFinalStatusPlacement a) (ordinaryFinalStatusPlacement b) (a.scoped.preserved bodyA.permissions)
    (b.scoped.preserved bodyB.permissions) seedFinalize_status_checked.1 seedFinalize_status_checked.2
    seedFinalizeStatus_decode statusFlow ⟨emitted.pc, fun r h => emitted.regs r (project r h)⟩
  have small : ∀ r : Reg, r ∈ ([0, 2] : List Reg) → r ∈ statusRegs := by decide +kernel
  have statusCommon : PublicFlow [0, 2] (ordinaryFinalStatus a) (ordinaryFinalStatus b) :=
    ⟨statusSame.pc, fun r h => statusSame.regs r (small r h)⟩
  have shape : (callerLeave 0).dropLast ++ [Crypto.SHA512Block.RISCV64.scalar .ret 2] = callerLeave 0 := by
    decide +kernel
  have knownLeave : (publicPath (callerLeave 0).dropLast [0, 2]).isSome = true := by decide +kernel
  have events := scalarReturn_observedPublic statusCommon knownLeave
  rw [shape] at events
  have tailA := bodyA.append statusA
  have tailB := bodyB.append statusB
  have retA := borrowedSegment_observed (ordinaryFinalReturn_fromMemory (ordinaryFinalReturnMemory a))
    seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode (a.scoped.preserved tailA.permissions)
  have retB := borrowedSegment_observed (ordinaryFinalReturn_fromMemory (ordinaryFinalReturnMemory b))
    seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode (b.scoped.preserved tailB.permissions)
  refine ⟨_, tailA.append retA, tailB.append (events.symm ▸ retB), ?_⟩
  simp only [List.length_append, observePolyCode_length, resetCost, statusCost]
  have budget : resetIndexCode.length + seedFinalizeStatus.length + (callerLeave 0).length ≤ 18 := by decide +kernel
  omega

end Crypto.SHA512Blocks.RISCV64.Caller
