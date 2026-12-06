import Proofs.Ed25519FePow.RISCV64Exit
import Proofs.Ed25519PublicKey.RISCV64PowerLoopPublicTrace

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace PowerLoopPublicMatch borrowedSegment_matchedPublic_count borrowedSegment_observed
    fieldAt observePolyCode observePolyCode_length powerLoop powerLoop_sailTraceMatched_count powerOutputCode
    powerReturnCode powerSquared scalarReturn_observedPublic)
open Crypto.Poly1305.RISCV64 (PublicFlow execute execute_append publicPath decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar)
open EthLib.Base.ByteOrder (ofLE)

private theorem entry_public {base : Addr} {a b : Invocation base} (h : SamePublic a b) :
    PublicFlow [0, 2, 10, 11, 12] a.cpu b.cpu := by
  refine ⟨a.entry.trans b.entry.symm, ?_⟩
  intro r held
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact h.stack
  · exact h.source
  · exact h.table
  · exact h.destination

private theorem output_public {s t : CPU} (h : PowerLoopPublicMatch s t) : PublicFlow [0, 2, 8] s t := by
  refine ⟨h.pc, ?_⟩
  intro r held
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact h.stack
  · exact h.output

private theorem entry_decode (m : Machine) (n : Nat) (profile : DecodeProfile m) (index : n < entryImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk entryImage m n := by
  apply ed25519fepowentryDecodeAtStarts m profile
  rw [← Option.some.inj ed25519fepowentryDecodeStartsComplete]
  exact List.mem_range.mpr index

private theorem output_decode (m : Machine) (n : Nat) (profile : DecodeProfile m) (index : n < outputImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk outputImage m n := by
  apply ed25519fepowoutputDecodeAtStarts m profile
  rw [← Option.some.inj ed25519fepowoutputDecodeStartsComplete]
  exact List.mem_range.mpr index

private theorem status_decode (m : Machine) (n : Nat) (profile : DecodeProfile m) (index : n < statusImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk statusImage m n := by
  apply ed25519fepowstatusDecodeAtStarts m profile
  rw [← Option.some.inj ed25519fepowstatusDecodeStartsComplete]
  exact List.mem_range.mpr index

private theorem restore_decode (m : Machine) (n : Nat) (profile : DecodeProfile m) (index : n < returnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk returnImage m n := by
  apply ed25519fepowreturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519fepowreturnDecodeStartsComplete]
  exact List.mem_range.mpr index

private def entryRegs := (publicPath powerSetup [0, 2, 10, 11, 12]).getD []
private def outputRegs := (publicPath powerOutputCode [0, 2, 8]).getD []
private def statusRegs := (publicPath [successStatus] outputRegs).getD []

def instructionBound : Nat := 255 * 8256 + 128

set_option maxRecDepth 8192 in
private theorem matched_entry {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    ∃ events, BorrowedSailTrace (scope base a.cpu).protected a.cpu events (powerEntered a.cpu) ∧
      BorrowedSailTrace (scope base b.cpu).protected b.cpu events (powerEntered b.cpu) ∧
      PowerLoopPublicMatch (powerEntered a.cpu) (powerEntered b.cpu) ∧ events.length = powerSetup.length := by
  obtain ⟨_, entryA, entryB, entered, headCount⟩ := borrowedSegment_matchedPublic_count
    (image := entryImage) (code := powerSetup) (s := a.cpu) (t := b.cpu)
    (entry_from_memory a.entryMemory) (entry_from_memory b.entryMemory) a.permissions b.permissions
    (by decide +kernel) (by decide +kernel) entry_decode
    (show publicPath powerSetup [0, 2, 10, 11, 12] = some entryRegs from by decide +kernel) (entry_public same)
  have start : PowerLoopPublicMatch (powerEntered a.cpu) (powerEntered b.cpu) := ⟨entered.pc, entered.regs 2#5 (by decide +kernel),
    entered.regs 8#5 (by decide +kernel), entered.regs 18#5 (by decide +kernel)⟩
  exact ⟨_, entryA, entryB, start, headCount⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem matched_exit {s t : CPU} {a b : BorrowScope}
    (ea : ExitSteps s a.protected) (eb : ExitSteps t b.protected) (ready : PowerLoopPublicMatch s t)
    (sa : ScopedPermissions a s.mem) (sb : ScopedPermissions b t.mem) :
    ∃ events, BorrowedSailTrace a.protected s events (powerReturned s) ∧
      BorrowedSailTrace b.protected t events (powerReturned t) ∧
      events.length = powerOutputCode.length + [successStatus].length + powerReturnCode.length := by
  obtain ⟨copyEvents, copyA, copyB, copied, copyCount⟩ := borrowedSegment_matchedPublic_count ea.copy eb.copy
    sa sb
    (by decide +kernel) (by decide +kernel) output_decode
    (show publicPath powerOutputCode [0, 2, 8] = some outputRegs from by decide +kernel) (output_public ready)
  obtain ⟨zeroEvents, zeroA, zeroB, zeroed, zeroCount⟩ := borrowedSegment_matchedPublic_count ea.status eb.status
    (sa.preserved copyA.permissions) (sb.preserved copyB.permissions)
    (by decide +kernel) (by decide +kernel) status_decode
    (show publicPath [successStatus] outputRegs = some statusRegs from by decide +kernel) copied
  have copyShape (u : CPU) : powerCopied u = execute [successStatus] (execute powerOutputCode u) := by
    simp only [powerCopied, execute_append]
  have tailA : BorrowedSailTrace a.protected (execute powerOutputCode s) zeroEvents (powerCopied s) :=
    (congrArg (BorrowedSailTrace a.protected (execute powerOutputCode s) zeroEvents) (copyShape s)).mpr zeroA
  have tailB : BorrowedSailTrace b.protected (execute powerOutputCode t) zeroEvents (powerCopied t) :=
    (congrArg (BorrowedSailTrace b.protected (execute powerOutputCode t) zeroEvents) (copyShape t)).mpr zeroB
  have fullA : BorrowedSailTrace a.protected s (copyEvents ++ zeroEvents) (powerCopied s) := copyA.append tailA
  have fullB : BorrowedSailTrace b.protected t (copyEvents ++ zeroEvents) (powerCopied t) := copyB.append tailB
  have included : ∀ r : Reg, r ∈ [0, 2] → r ∈ statusRegs := by decide +kernel
  have flow : PublicFlow [0, 2] (execute [successStatus] (execute powerOutputCode s))
      (execute [successStatus] (execute powerOutputCode t)) := ⟨zeroed.pc, fun r hr => zeroed.regs r (included r hr)⟩
  have finalFlow : PublicFlow [0, 2] (powerCopied s) (powerCopied t) :=
    (congrArg₂ (PublicFlow [0, 2]) (copyShape s) (copyShape t)).mpr flow
  have restoreA := borrowedSegment_observed ea.restore (by decide +kernel) (by decide +kernel) restore_decode
    (sa.preserved fullA.permissions)
  have restoreB := borrowedSegment_observed eb.restore (by decide +kernel) (by decide +kernel) restore_decode
    (sb.preserved fullB.permissions)
  have retCode : powerReturnCode = powerReturnCode.dropLast ++ [scalar .ret 2] := by decide +kernel
  have matched : observePolyCode powerReturnCode (powerCopied s) =
      observePolyCode powerReturnCode (powerCopied t) := by
    rw [retCode]
    exact scalarReturn_observedPublic finalFlow (by decide +kernel)
  refine ⟨_, fullA.append restoreA, fullB.append (matched.symm ▸ restoreB), ?_⟩
  simp only [List.length_append, copyCount, zeroCount, observePolyCode_length]

attribute [local irreducible] powerLoop powerComputed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem matched_call {base : Addr} {a b : Invocation base} (same : SamePublic a b) (ra : Powered a) (rb : Powered b) :
    ∃ events,
      BorrowedSailTrace (scope base a.cpu).protected a.cpu events (powerReturned (powerComputed a.cpu)) ∧
      BorrowedSailTrace (scope base b.cpu).protected b.cpu events (powerReturned (powerComputed b.cpu)) ∧
      events.length ≤ instructionBound := by
  let s := powerEntered a.cpu
  let t := powerEntered b.cpu
  have shapeA : powerComputed a.cpu = powerLoop s 255 := by unfold powerComputed; rfl
  have shapeB : powerComputed b.cpu = powerLoop t 255 := by unfold powerComputed; rfl
  obtain ⟨_, entryA, entryB, start, headCount⟩ := matched_entry same
  let m := round_inputs a
  let n := round_inputs b
  have words (i : Nat) (hi : i < 255) :
      let left := powerSquared (powerLoop s i)
      let right := powerSquared (powerLoop t i)
      let atWord := BitVec.ofNat 64 (8 * ((254 - i) / 64))
      left.mem.read64 (left.reg 18#5 + atWord) = right.mem.read64 (right.reg 18#5 + atWord) := by
    exact (m.constant i hi).trans ((congrArg (fun e => exponentWord (ofLE e) ((254 - i) / 64)) same.exponent).trans
      (n.constant i hi).symm)
  obtain ⟨_, loopA, loopB, finished, loopCount⟩ := powerLoop_sailTraceMatched_count
    (a.permissions.preserved entryA.permissions) (b.permissions.preserved entryB.permissions)
    start 255 (by decide) ra.rounds rb.rounds m.round n.round m.index n.index words
  have beforeA := entryA.append ((congrArg (fun last => BorrowedSailTrace (scope base a.cpu).protected s _ last) shapeA).mpr loopA)
  have beforeB := entryB.append ((congrArg (fun last => BorrowedSailTrace (scope base b.cpu).protected t _ last) shapeB).mpr loopB)
  have ready : PowerLoopPublicMatch (powerComputed a.cpu) (powerComputed b.cpu) := shapeA.symm ▸ shapeB.symm ▸ finished
  let ea := exit_steps a ra
  let eb := exit_steps b rb
  obtain ⟨_, suffixA, suffixB, tailCount⟩ := matched_exit ea eb ready
    (a.permissions.preserved beforeA.permissions) (b.permissions.preserved beforeB.permissions)
  refine ⟨_, beforeA.append suffixA, beforeB.append suffixB, ?_⟩
  have edge : powerSetup.length + (powerOutputCode.length + [successStatus].length + powerReturnCode.length) ≤ 128 := by decide +kernel
  simp only [List.length_append, headCount, tailCount, instructionBound]
  omega

end Crypto.Ed25519.FePow.RISCV64
