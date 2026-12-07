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

theorem realize {base : Address} (c : Invocation base) (env : c.Environment)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) c.cpu events out) (result : Result c out) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨actual, scheduled, cpu, memory⟩ := native.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have dest := read_output c (fun p h => memory p (.inr (.inl h)))
  have mono := modeled_abi_of_projection c.cpu c.cpu out actual rfl cpu result.abi
  refine ⟨actual, scheduled, ⟨?_, ?_, ?_, ?_, mono, ?_, ?_⟩, native.borrowed_accesses c.permissions⟩
  · intro value answer
    rw [← dest]
    exact result.value value answer
  · intro no p inside
    exact (memory p (.inr (.inl inside))).symm.trans (result.failure no p inside)
  · intro p held stack outside
    exact (memory p held).symm.trans (result.frame p held stack outside)
  · exact (congrArg State.pc cpu).symm.trans result.returns
  · exact (congrArg State.status cpu).symm.trans result.live
  · have g : out.readReg64 .x0 = actual.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (s : State) => s.readReg64 .x0) cpu
    exact g.symm.trans result.status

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
  scheduled := fun {base} c env ev out => LinkedSchedule (imageAt base) env 0 c.cpu ev out
  costed := fun {base} c env _ ev out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu ev out ∧ cost = ev.length
  samePublic := SamePublic

namespace bls_fp2_sqrt

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    have own : SamePublic c c := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨_, _, trace, bound, native, _, facts, _⟩ := whole_pair c c own
    obtain ⟨out, scheduled, value, permitted⟩ := realize c env native facts
    exact ⟨out, trace, scheduled, bound, value, fun e seen a ha =>
      (List.mem_singleton.mp ha).symm ▸ permitted e seen⟩
  · intro base c d envS envT shared _
    obtain ⟨_, _, trace, _, serialS, serialT, valueS, valueT⟩ := whole_pair c d shared
    obtain ⟨outS, runS, _, _⟩ := realize c envS serialS valueS
    obtain ⟨outT, runT, _, _⟩ := realize d envT serialT valueT
    exact ⟨outS, outT, trace, trace.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_sqrt
end Crypto.BlsFp2Sqrt.ARM64
