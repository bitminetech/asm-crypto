import Proofs.BlsFp2Sqrt.ExclusiveCell
import Proofs.BlsFp2Sqrt.ARMClipped
import Proofs.BlsFp2Sqrt.ARMFPCR
import Proofs.BlsFp2Sqrt.ARMWhole
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

private theorem read_output {base : Address} (c : Invocation base) {m n : Arm64.Memory}
    (same : ∀ p, (outputArea c.cpu).Contains p → m.cells p = n.cells p) :
    readFp2 m (outputArea c.cpu).base = readFp2 n (outputArea c.cpu).base := by
  have localWord (i : Fin 2) : readWords m ((outputArea c.cpu).base + BitVec.ofNat 64 (48 * Fin.val i)) =
      readWords n ((outputArea c.cpu).base + BitVec.ofNat 64 (48 * Fin.val i)) := by
    have range : 48 * Fin.val i + 48 ≤ 96 := by have := i.isLt; omega
    apply read_field_agree _ (regionSlice_valid _ (48 * Fin.val i) 48 c.outputValid range)
    exact fun p hit => same p (regionSlice_inside _ (48*Fin.val i) 48 c.outputValid range p hit)
  have low := localWord 0
  change readWords m ((outputArea c.cpu).base + 0#64) = _ at low
  have addressZero : BitVec.ofNat 64 (48 * (0 : Fin 2).val) = 0#64 := rfl
  simp only [addressZero, BitVec.add_zero] at low
  have high := localWord 1
  change readWords m ((outputArea c.cpu).base + 48#64) =
    readWords n ((outputArea c.cpu).base + 48#64) at high
  unfold readFp2
  rw [low, high]

open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path view_mem)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)
def Executed {base : Address} (c : Invocation base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)

private theorem clipped_public {base : Address} {c d : Invocation base}
    (pub : SamePublic c d) : SamePublic (clipped c) (clipped d) := by
  refine ⟨⟨pub.layout.stack, pub.layout.input, pub.layout.output⟩, pub.link, ?_⟩
  change accepted (view (scope base c.cpu) c.cpu) = accepted (view (scope base d.cpu) d.cpu)
  simpa only [accepted, view_input] using pub.accepted

set_option maxHeartbeats 2000000 in
theorem realize {base : Address} (c : Invocation base) (env : c.Environment)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) (clipped c).cpu events out) (result : Result (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  have start : (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl
  have accesses := native.borrowed_accesses (by rw [start]; exact view_scoped _ _)
  obtain ⟨serial, path, restored, frame⟩ := restore_linked_path native c.cpu start
  obtain ⟨actual, scheduled, cpu, memory⟩ := path.scheduled_owned env accesses 0 c.cpu rfl (fun _ _ => rfl)
  have dest := read_output c (fun p h => memory p (.inr (.inl h)))
  have projected : CPUProjection out = CPUProjection actual := by
    rw [restored]; exact cpu
  have abi := modeled_abi_of_projection c.cpu (clipped c).cpu out actual rfl projected result.abi
  have input : inputValue (clipped c).cpu = inputValue c.cpu := view_input _ _
  refine ⟨actual, ⟨scheduled, scheduledFPCR scheduled, serial, path, frame⟩,
    ⟨?_, ?_, ?_, ?_, abi, ?_, ?_⟩, accesses⟩
  · intro value answer
    have val := result.value value (by rw [input]; exact answer)
    rw [restored, view_fp2] at val
    rw [← dest]
    exact val
  · intro no p inside
    have unchanged := result.failure (by rw [input]; exact no) p inside
    have hit : (scope base c.cpu).exclusive p := .inl inside
    rw [restored, start, view_mem, view_mem, exclusive_cell hit, exclusive_cell hit] at unchanged
    exact (memory p (.inr hit)).symm.trans unchanged
  · intro p held stack outside
    exact (memory p held).symm.trans (frame p (fun hit => hit.elim outside stack))
  · exact (congrArg State.pc projected).symm.trans result.returns
  · exact (congrArg State.status projected).symm.trans result.live
  · have g : out.readReg64 .x0 = actual.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (s : State) => s.readReg64 .x0) projected
    simpa only [accepted, input] using g.symm.trans result.status

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun c env ev out => Executed c env ev out
  costed := fun c env _ ev out cost =>
    Executed c env ev out ∧ cost = ev.length
  samePublic := SamePublic

namespace bls_fp2_sqrt

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    have own : SamePublic c c := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨_, _, trace, bound, native, _, facts, _⟩ := whole_pair (clipped c) (clipped c) (clipped_public own)
    obtain ⟨out, scheduled, value, permitted⟩ := realize c env native facts
    exact ⟨out, trace, scheduled, bound, value, fun e seen a ha =>
      (List.mem_singleton.mp ha).symm ▸ permitted e seen⟩
  · intro base c d envS envT shared _
    obtain ⟨_, _, trace, _, serialS, serialT, valueS, valueT⟩ := whole_pair (clipped c) (clipped d) (clipped_public shared)
    obtain ⟨outS, runS, _, _⟩ := realize c envS serialS valueS
    obtain ⟨outT, runT, _, _⟩ := realize d envT serialT valueT
    exact ⟨outS, outT, trace, trace.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_sqrt
end Crypto.BlsFp2Sqrt.ARM64
