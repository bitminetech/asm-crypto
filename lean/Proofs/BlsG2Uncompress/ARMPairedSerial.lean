import Proofs.BlsG2Uncompress.ARMFinite
import Proofs.BlsG2Uncompress.ARMInfinityPair
import Proofs.BlsG2Uncompress.ARMHeaderRejectPair

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Neg (Point)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def pointBytes (origin out : State) : Point :=
  BlsG2Double.readPoint out.mem (output origin).base

structure SerialResult {base : Address} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = status (inputBytes c.cpu)
  returned : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  resultPoint : ∀ p, reference (inputBytes c.cpu) = some p → pointBytes c.cpu out = p
  rejected : reference (inputBytes c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem serial_rejected {base : Address} {c : Invocation base} {out : State}
    (facts : RejectedHeader c out) (refusal : reference (inputBytes c.cpu) = none) :
    SerialResult c out := by
  refine ⟨?_, facts.returns, facts.stack, facts.regs, facts.running, ?_, ?_, ?_⟩
  · rw [status, refusal]
    exact facts.status
  · intro p result
    rw [refusal] at result
    cases result
  · intro _ p held
    exact facts.frame p (fun hit => c.stackOutput p ⟨hit, held⟩)
  · intro p outside _
    exact facts.frame p outside


theorem serial_accepted {base : Address} {c : Invocation base} {out : State} {v : Point}
    (facts : Accepted c out v) (yes : reference (inputBytes c.cpu) = some v) :
    SerialResult c out := by
  refine ⟨?_, facts.returns, facts.stack, facts.regs, facts.running, ?_, ?_, facts.frame⟩
  · rw [status, yes]
    exact facts.status
  · intro p result
    rw [yes, Option.some.injEq] at result
    exact facts.point.trans result
  · intro bad
    rw [yes] at bad
    cases bad

theorem infinity_reference (s : State) (compressed : (wireHeader s).getLsbD 7 = true)
    (inf : (wireHeader s).getLsbD 6 = true) :
    reference (inputBytes s) = if validInfinity s then some infinityPoint else none := by
  have head : (inputBytes s)[0] = UInt8.ofBitVec (wireHeader s) := input_head s
  have check : UInt8.ofBitVec (wireHeader s) = 0xc0 ↔ wireHeader s = 0xc0#8 := by
    rw [← UInt8.toBitVec_inj]
    rfl
  rw [dispatch_eq _ _ head, dispatch, if_pos compressed, if_pos inf]
  have tail : tailValue s.mem (input s).base = 0#64 ↔
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (inputBytes s)) 1 = true :=
    tail_value_eq _ _
  simp only [validInfinity, check, tail]

def pairedBound := signedBound + 55 + 72

def PairedCompletes {base : Address} (a b : Invocation base) : Prop :=
  ∃ outA outB events, events.length ≤ pairedBound ∧
    LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
    SerialResult a outA ∧ SerialResult b outB

private theorem rejected {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {outA outB : State} {events : List Crypto.ARM64.Imported.InstructionObservation}
    (bound : events.length ≤ pairedBound) (runA : LinkedExecution (imageAt base) a.cpu events outA)
    (runB : LinkedExecution (imageAt base) b.cpu events outB)
    (badA : RejectedHeader a outA) (badB : RejectedHeader b outB)
    (refusal : reference (inputBytes a.cpu) = none) : PairedCompletes a b := by
  have other : reference (inputBytes b.cpu) = none := by rw [← same.encoding]; exact refusal
  exact ⟨outA, outB, events, bound, runA, runB, serial_rejected badA refusal, serial_rejected badB other⟩


private theorem accepted {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {outA outB : State} {events : List Crypto.ARM64.Imported.InstructionObservation} {v : Point}
    (bound : events.length ≤ pairedBound) (runA : LinkedExecution (imageAt base) a.cpu events outA)
    (runB : LinkedExecution (imageAt base) b.cpu events outB)
    (okA : Accepted a outA v) (okB : Accepted b outB v)
    (yes : reference (inputBytes a.cpu) = some v) : PairedCompletes a b := by
  have other : reference (inputBytes b.cpu) = some v := by rw [← same.encoding]; exact yes
  exact ⟨outA, outB, events, bound, runA, runB, serial_accepted okA yes, serial_accepted okB other⟩

private theorem short_bound : 86 ≤ pairedBound := by
  unfold pairedBound
  omega

private theorem parse_bound : 47 + 2 * BlsFpFromBytes.StandardARM64.stepBound ≤ pairedBound := by
  unfold pairedBound signedBound rootBound
  omega

private theorem finite_cases {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true)
    (finite : (wireHeader a.cpu).getLsbD 6 = false) : PairedCompletes a b := by
  cases high : BlsFpFromBytes.reference (clearedEncoding a.cpu) with
  | none =>
    obtain ⟨_, _, _, n, ea, eb, ha, hb⟩ := paired_rejected_parse a b same compressed finite high
    exact rejected a b same (n.trans (Nat.le_trans (by omega) parse_bound)) ea eb ha hb
      (high_rejection_reference _ compressed finite high)
  | some hi =>
    cases low : BlsFpFromBytes.reference (lowEncoding a.cpu) with
    | none =>
      obtain ⟨_, _, _, n, ea, eb, ha, hb⟩ := paired_rejected_low a b same compressed finite high low
      exact rejected a b same (n.trans parse_bound) ea eb ha hb (low_rejection_reference _ compressed finite high low)
    | some lo =>
      cases ok : BlsFp2Sqrt.reference (rhs ⟨lo, hi⟩) with
      | none =>
        obtain ⟨_, _, _, n, ea, eb, ha, hb, bad, _⟩ := paired_rejected_root a b same compressed finite high low ok
        have bound : rootBound + 10 ≤ pairedBound := by unfold pairedBound signedBound; omega
        exact rejected a b same (n.trans bound) ea eb ha hb bad
      | some y =>
        obtain ⟨_, _, _, n, ea, eb, ha, hb⟩ := paired_finite a b same compressed finite high low ok
        exact accepted a b same n ea eb ha hb (finite_reference_ok compressed finite high low ok)

theorem paired_serial {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    PairedCompletes a b := by
  cases compressed : (wireHeader a.cpu).getLsbD 7 with
  | false =>
    obtain ⟨_, _, _, n, ea, eb, ha, hb⟩ := paired_invalid_header a b same compressed
    have head : (inputBytes a.cpu)[0] = UInt8.ofBitVec (wireHeader a.cpu) := input_head _
    apply rejected a b same (n.trans (Nat.le_trans (by decide) short_bound)) ea eb ha hb
    rw [dispatch_eq _ _ head, dispatch, compressed]
    rfl
  | true =>
    cases flag : (wireHeader a.cpu).getLsbD 6 with
    | false => exact finite_cases a b same compressed flag
    | true =>
      have ref := infinity_reference a.cpu compressed flag
      by_cases ok : validInfinity a.cpu
      · obtain ⟨_, _, _, n, ea, eb, ha, hb⟩ := paired_accepted_infinity a b same compressed flag ok
        rw [if_pos ok] at ref
        exact accepted a b same (n.trans short_bound) ea eb
          ⟨ha.value, ha.pc, ha.stack, ha.saved, ha.live, ha.frame, ha.point⟩
          ⟨hb.value, hb.pc, hb.stack, hb.saved, hb.live, hb.frame, hb.point⟩ ref
      · obtain ⟨_, _, _, n, ea, eb, ha, hb⟩ := paired_rejected_infinity a b same compressed flag ok
        rw [if_neg ok] at ref
        exact rejected a b same (n.trans (Nat.le_trans (by decide) short_bound)) ea eb ha hb ref

#print axioms serial_rejected
#print axioms serial_accepted
#print axioms infinity_reference
#print axioms paired_serial

end Crypto.BlsG2Uncompress.ARM64
