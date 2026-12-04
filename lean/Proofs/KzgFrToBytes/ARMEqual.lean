import Proofs.KzgFrToBytes.ARMTrace

namespace Crypto.Kzg.FrToBytes.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)

private theorem output_from_cells {base : Word} {c : Invocation base} {m n : Arm64.Memory}
    (cells : SameCellsOn (scope base c.cpu).protected m n) :
    readLimbs m (outputRegion c.cpu).base = readLimbs n (outputRegion c.cpu).base := by
  have limb (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) =
      n.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    apply cells
    exact .inr (.inr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.outputValid _ (by change off + i.val < 32; have := i.isLt; omega)))
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

private theorem transport_result {base : Word} {c : Invocation base} {serial actual : State}
    (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn (scope base c.cpu).protected serial.mem actual.mem)
    (result : Result c serial) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  refine ⟨?_, (congrArg State.pc cpu).symm.trans result.returns, (congrArg State.status cpu).symm.trans result.running,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · rw [← output_from_cells cells]
    exact result.bytes
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)

private def events {base : Word} (c : Invocation base) (first setup mul keep encode exit : List InstructionObservation) :=
  first ++ [instructionObservation call (entered c.cpu)] ++
    (setup ++ [instructionObservation Crypto.Kzg.FrCanonical.ARM64.call (Crypto.Kzg.FrCanonical.ARM64.entered c.child.cpu)] ++
      mul ++ keep) ++ encode ++ exit

private def Trace {base : Word} (c : Invocation base) (seen : List InstructionObservation) : Prop :=
  ∃ first setup mul keep encode exit w, seen = events c first setup mul keep encode exit ∧
    Path c first setup mul keep encode exit ∧ Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c) ∧
    (childFinish c).mem = nestedMemory c w ∧ EncodingFacts (childFinish c) ∧ ReturnFacts c

private theorem bounded {base : Word} {c : Invocation base} {first setup mul keep encode exit : List InstructionObservation}
    (path : Path c first setup mul keep encode exit) : (events c first setup mul keep encode exit).length ≤ 266 := by
  simp only [events, List.length_append, List.length_singleton, path.entryProof.event_count,
    path.child.entry.event_count, path.child.multiply.event_count, path.child.tail.event_count, path.encoding.event_count,
    path.tail.event_count]
  rw [Crypto.Kzg.FrMul.ARM64.verified_code.1]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out seen, Trace c seen ∧ LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧
      seen.length ≤ 266 ∧ Result c out ∧ ∀ e ∈ seen, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨setup, mul, keep, nested, result, w, mem⟩ := c.child_path
  have memory := c.nested_memory mem
  have encode := Invocation.encode_result result memory
  have returned := Invocation.return_facts result memory encode
  obtain ⟨first, stores, exit, path⟩ := c.native_path nested result encode returned
  obtain ⟨out, scheduled, cpu, held⟩ := path.linked.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, _, ⟨first, setup, mul, keep, stores, exit, w, rfl, path, result, memory, encode, returned⟩,
    scheduled, bounded path, transport_result cpu held (serial_result result encode returned memory),
    path.linked.borrowed_accesses c.permissions⟩

private theorem public_run {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {xs ys : List InstructionObservation} (x : Trace a xs) (y : Trace b ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, rfl, p, aResult, aMem, aEnc, aRet⟩ := x
  obtain ⟨_, _, _, _, _, _, _, rfl, q, bResult, bMem, bEnc, bRet⟩ := y
  exact public_trace same p q aResult bResult aMem bMem aEnc bEnc aRet bRet

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 266
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_fr_to_bytes

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, seen, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, seen, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, seenA, traceA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, _, traceB, runB, _, _, _⟩ := run_call b envB
    rw [← public_run same traceA traceB] at runB
    exact ⟨outA, outB, seenA, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fr_to_bytes
end Crypto.Kzg.FrToBytes.ARM64
