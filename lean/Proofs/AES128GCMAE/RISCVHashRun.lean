import Proofs.AES128GCMAE.RISCVHashLayout
import Proofs.AES128GHASH.RISCV64.CallPublic

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open AES128GHASH.RV64 (Replay observations callCode count runCall fullWords message SerialInvocation GhashOp)
open Crypto.Reference (gcmRequired)

def hashEvents (s : CPU) : List (List Access) := observations (callCode (count s).toNat) s

theorem associated_source {base : Addr} (call : Invocation base) : HashSource call (aadPayload call) := by
  obtain ⟨valid, subset⟩ := aad_payload_geometry call
  refine ⟨valid, fun p h => call.aadAccess.bytes p (subset p h), ?_, ?_⟩
  · intro p h
    exact call.separate p (.inl ((stack_slot call 640 32 (by decide)).2 p h.1))
      (.inr (.inr (.inr (.inl (subset p h.2)))))
  · intro p h
    exact call.separate p (.inl ((work_slot_geometry call 768 16 (by decide)).2 p h.1))
      (.inr (.inr (.inr (.inl (subset p h.2)))))

theorem ciphertext_source {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    HashSource call (ciphertextPayload call) := by
  obtain ⟨valid, subset⟩ := ciphertext_payload_geometry call room
  refine ⟨valid, fun p h => call.outputAccess.bytes p (subset p h), ?_, ?_⟩
  · intro p h
    exact call.stackOutput p ⟨(stack_slot call 640 32 (by decide)).2 p h.1, subset p h.2⟩
  · intro p h
    exact call.stackOutput p ⟨(work_slot_geometry call 768 16 (by decide)).2 p h.1, subset p h.2⟩

theorem lengths_source {base : Addr} (call : Invocation base) : HashSource call (workSlot call.cpu 784 16) := by
  have ⟨valid, subset⟩ := work_slot_geometry call 784 16 (by decide)
  refine ⟨valid, fun p h => call.stackAccess.bytes p (subset p h), ?_, ?_⟩
  · rw [hashStack, work_slot_position]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ 640 32 1456 16 call.stackAccess.valid (by decide)
      (by change 1456 + 16 ≤ 1600; decide)
  · exact workspace_disjoint call 768 16 784 16 (by decide) (by decide)

private theorem replay_events {base : Addr} {s out : CPU} {ops : List GhashOp} {events : List (List Access)}
    (run : Replay base s ops events out) : events = observations ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => simp only [observations, ih]

structure HashResult {base : Addr} (call : Invocation base) (src : Region) (resume : Nat) (s out : CPU) : Prop where
  returns : out.pc = wrapperPC base resume
  stack : out.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call.cpu out
  payload : out.reg 23#5 = (ciphertextPayload call).base
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  value : (fullWords out.mem (workSlot call.cpu 768 16).base).pack =
    AES128GHASH.ethUpdate (fullWords s.mem (workSlot call.cpu 768 16).base).pack
      (fullWords s.mem (workSlot call.cpu 704 16).base).pack (message s.mem src.base src.bytes)
  frame : ∀ p, ¬(hashStack call.cpu).Contains p → ¬(workSlot call.cpu 768 16).Contains p →
    out.mem.cells p = s.mem.cells p

attribute [local irreducible] runCall

set_option maxRecDepth 11000 in
theorem hash_run {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)} {r : Region} {resume : Nat}
    (path : NativePath call call.cpu prior s) (placed : PlacedHash call r resume s) (source : HashSource call r)
    (even : resume % 2 = 0) :
    NativePath call s (hashEvents s) (runCall s) ∧ HashResult call r resume s (runCall s) := by
  let invocation := serial_hash call path placed source even
  obtain ⟨trace, run⟩ := AES128GHASH.RV64.replay_serial_call invocation
  change Replay (hashBase base) s (callCode (count s).toNat) trace (runCall s) at run
  have traceEq : trace = hashEvents s := replay_events run
  rw [traceEq] at run
  have native : NativePath call s (hashEvents s) (runCall s) := by
    have done := NativePath.hash run (call.permissions.preserved path.keeps_permission)
      invocation.code invocation.executable (path.keeps_placement call.hashPlacement) (.done _)
    simpa only [List.append_nil] using done
  have correct := AES128GHASH.RV64.run_serial_call_correct invocation
  have keep (r : Reg) (h : AES128GHASH.RV64.preservedReg r) : (runCall s).reg r = s.reg r := correct.saved r h
  refine ⟨native, ⟨correct.returned.trans placed.link, correct.stack.trans placed.stack,
    ⟨(keep 18#5 (by unfold AES128GHASH.RV64.preservedReg; decide)).trans placed.work.iv, (keep 19#5 (by unfold AES128GHASH.RV64.preservedReg; decide)).trans placed.work.input,
      (keep 20#5 (by unfold AES128GHASH.RV64.preservedReg; decide)).trans placed.work.associated, (keep 21#5 (by unfold AES128GHASH.RV64.preservedReg; decide)).trans placed.work.output,
      (keep 22#5 (by unfold AES128GHASH.RV64.preservedReg; decide)).trans placed.work.count⟩,
    (keep 23#5 (by unfold AES128GHASH.RV64.preservedReg; decide)).trans placed.payload, fun r h => keep r (h.elim Or.inl (fun same => .inr (.inl same))), ?_, ?_⟩⟩
  · have val := correct.output
    change (fullWords (runCall s).mem (s.reg 10#5)).pack =
      AES128GHASH.ethUpdate (fullWords s.mem (s.reg 10#5)).pack (fullWords s.mem (s.reg 11#5)).pack
        (message s.mem (s.reg 12#5) (count s).toNat) at val
    rw [placed.state, placed.key, placed.input, count, placed.count] at val
    exact val
  · intro p offFrame offState
    apply correct.frame p
    · change ¬(AES128GHASH.RV64.frameRegion s).Contains p
      rw [AES128GHASH.RV64.frameRegion, Crypto.HMACSHA256.stackRegion, placed.stack, workspace_address]
      simpa [hashStack, Crypto.HMACSHA256.regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc] using offFrame
    · change ¬(AES128GHASH.RV64.stateRegion s).Contains p
      rw [AES128GHASH.RV64.stateRegion, placed.state]
      exact offState

end Crypto.AES128GCMAE.RISCV64
