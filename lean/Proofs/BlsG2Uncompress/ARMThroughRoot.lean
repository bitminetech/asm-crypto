import Proofs.BlsG2Uncompress.ARMRoot

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp2Add (Element)

def rootBound :=
  (38 + 2 * BlsFpFromBytes.StandardARM64.stepBound) + (3 + BlsFp2SquareStandard.ARM64.stepCount) +
    (4 + BlsFp2MulStandard.ARM64.code.length) + (5 + BlsFp2AddStandard.ARM64.stepCount) +
    (3 + BlsFp2Sqrt.ARM64.instructionBound)

theorem paired_through_root {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding a.cpu) = some lo) :
    ∃ sa sb ev, ev.length ≤ rootBound ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      Rooted base a.cpu sa ⟨lo, hi⟩ ∧ Rooted base b.cpu sb ⟨lo, hi⟩ := by
  obtain ⟨_, _, e, n, ea, eb, pa, pb⟩ := paired_parsed a b same compressed finite high low
  obtain ⟨_, _, f, m, fa, fb, sa, sb⟩ := paired_square a b same pa pb
  obtain ⟨_, _, g, k, ga, gb, ca, cb⟩ := paired_cube a b same sa sb
  obtain ⟨_, _, h, l, ha, hb, aa, ab⟩ := paired_add a b same ca cb
  obtain ⟨_, _, i, j, ia, ib, ra, rb⟩ := paired_root a b same aa ab
  refine ⟨_, _, _, ?_, (((ea.append fa).append ga).append ha).append ia,
    (((eb.append fb).append gb).append hb).append ib, ra, rb⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n m.le) k.le) l.le) j

def rootFailureEvents (base : Address) (origin : State) : List InstructionObservation :=
  statusObservation .sqrt base (workingStack origin) 10#64 ::
    returnEvents (base + BitVec.ofNat 64 ExitLane.failure.offset) (workingStack origin) (origin.readReg64 .lr)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
private theorem reject_after_root {base : Address} (c : Invocation base) {pre : State}
    {x : Element} (parsed : Rooted base c.cpu pre x)
    (invalid : BlsFp2Sqrt.reference (rhs x) = none) :
    ∃ out, LinkedExecution (imageAt base) pre (rootFailureEvents base c.cpu) out ∧ RejectedHeader c out := by
  have status : pre.readReg64 .x0 = 10#64 := by
    rw [parsed.status, invalid]
    rfl
  let exit := execute StatusSite.sqrt.branch pre
  have branch := test_status .sqrt parsed.cursor parsed.context
  have failure : Cursor base c.cpu exit ExitLane.failure.offset := by
    have correct := branch.2.1
    rw [status] at correct
    exact correct
  have context := parsed.context.advance branch.1
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2)
  have kept (p) (held : (saveArea c.cpu).Contains p) :
      exit.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2).trans (parsed.saved p held)
  obtain ⟨finishRun, result⟩ := exit_call_traced c .failure failure context kept
  have tested := branch.1
  rw [status_observation .sqrt parsed.cursor parsed.context, status] at tested
  rw [failure.pc, failure.stack] at finishRun
  refine ⟨_, tested.append finishRun, ⟨result.value, result.pc, result.stack, result.saved, result.live, ?_⟩⟩
  intro p outside
  rw [result.memory, branch.2.2]
  exact parsed.frame p outside


theorem parsed_path (solve : Element → Option (Nat × Nat)) (head : UInt8) (hi lo : FieldElement) :
    finiteWith solve head (some hi) (some lo) = (solve ⟨lo, hi⟩).map (Crypto.BlsG2Uncompress.finish head ⟨lo, hi⟩) :=
  rfl

theorem nonsquare_reference {origin : State}
    (compressed : (wireHeader origin).getLsbD 7 = true) (finite : (wireHeader origin).getLsbD 6 = false)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding origin) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding origin) = some lo)
    (bad : BlsFp2Sqrt.reference (rhs ⟨lo, hi⟩) = none) :
    reference (inputBytes origin) = none := by
  rw [ordinary_reference origin compressed finite, high, low, finitePath, parsed_path]
  simp only [bad, Option.map_none]

theorem paired_rejected_root {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding a.cpu) = some lo)
    (bad : BlsFp2Sqrt.reference (rhs ⟨lo, hi⟩) = none) :
    ∃ sa sb ev, ev.length ≤ rootBound + 10 ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      RejectedHeader a sa ∧ RejectedHeader b sb ∧
      reference (inputBytes a.cpu) = none ∧ reference (inputBytes b.cpu) = none := by
  obtain ⟨_, _, ev, n, xa, xb, ra, rb⟩ := paired_through_root a b same compressed finite high low
  obtain ⟨sa, ya, ha⟩ := reject_after_root a ra bad
  obtain ⟨sb, yb, hb⟩ := reject_after_root b rb bad
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  have eq : rootFailureEvents base a.cpu = rootFailureEvents base b.cpu := by
    rw [rootFailureEvents, rootFailureEvents, work, same.returnAddress]
  have no := nonsquare_reference compressed finite high low bad
  have other : reference (inputBytes b.cpu) = none := (congrArg reference same.encoding).symm.trans no
  rw [← eq] at yb
  refine ⟨sa, sb, _, ?_, xa.append ya, xb.append yb, ha, hb, no, other⟩
  rw [List.length_append]
  exact Nat.add_le_add_right n 10

#print axioms paired_through_root
#print axioms parsed_path
#print axioms nonsquare_reference
#print axioms paired_rejected_root

end Crypto.BlsG2Uncompress.ARM64
