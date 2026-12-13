import Proofs.KzgShiftVals.ARMBookendsTrace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)
open Crypto.Kzg.FrSub (modulus)

def inputArray {base : Word} (c : Invocation base) : Array Nat :=
  Array.ofFn (fun i : Fin c.n => inputResidue c i.val)

def factorResidue {base : Word} (c : Invocation base) : Nat :=
  (readLimbs c.cpu.mem (factorArea c.cpu).base).value

theorem reference_lookup {base : Word} (c : Invocation base) (i : Nat) (fit : i < c.n) :
    (referenceResidues (inputArray c) (factorResidue c))[i]? = some (expectedResidue c i) := by
  rw [reference_index, inputArray, Array.getElem?_ofFn, dif_pos fit]
  rfl

private theorem canonical_bytes (residue : Nat) (canonical : residue < modulus) :
    ofLE (toLE 32 residue) = residue := by
  rw [ofLE_toLE]
  exact Nat.mod_eq_of_lt (canonical.trans (by decide +kernel))

structure ReferenceResult {base : Word} (c : Invocation base) (out : State) : Prop where
  machine : Result c out
  agrees : ∀ i < c.n,
    (referenceResidues (inputArray c) (factorResidue c))[i]? =
      some (readLimbs out.mem (scalarArea c i).base).value
  byteAgreement : ∀ i < c.n,
    (reference ((inputArray c).map (toLE 32)) (toLE 32 (factorResidue c)))[i]? =
      some (toLE 32 (readLimbs out.mem (scalarArea c i).base).value)

theorem exact_reference {base : Word} {c : Invocation base} {out : State} (result : Result c out) :
    ReferenceResult c out := by
  have agrees i fit := (reference_lookup c i fit).trans (congrArg some (result.values i fit).symm)
  have factor : ofLE (toLE 32 (factorResidue c)) = factorResidue c :=
    canonical_bytes _ c.factorCanonical
  have values : ((inputArray c).map (toLE 32)).map ofLE = inputArray c := by
    apply Array.ext
    · simp
    · intro i left right
      have fit : i < c.n := by simpa [inputArray] using right
      simp only [Array.getElem_map]
      apply canonical_bytes
      simpa only [inputArray, Array.getElem_ofFn] using c.valuesCanonical i fit
  refine ⟨result, agrees, fun i fit => ?_⟩
  rw [reference_from_residues, factor, values, Array.getElem?_map, agrees i fit]
  rfl

private theorem finished {base : Word} {c : Invocation base} {stop out : State} {trace ending : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu trace out)
    (final : LoopAt c stop c.n) (ret : Returned c stop out ending) : Result c out := by
  refine ⟨?_, ret.pc, complete_abi c path ret, ret.zero, ret.live, ?_⟩
  · rw [ret.memory]
    exact final.valuesDone
  · intro p _ away
    rw [ret.memory]
    exact final.memory.untouched p away

theorem paired {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    ∃ outS outT trace, trace.length = instructionBound c.n ∧
      LinkedExecution (imageAt base) c.cpu trace outS ∧ LinkedExecution (imageAt base) d.cpu trace outT ∧
      Result c outS ∧ Result d outT := by
  obtain ⟨head, headSize, enterS, enterT, startS, startT⟩ := start_paired same
  obtain ⟨stopS, stopT, body, bodySize, loopS, loopT, finalS, finalT⟩ := loop_paired same startS startT
  obtain ⟨tail, tailSize, exitS, exitT⟩ := end_paired same finalS finalT
  obtain ⟨_, resultS⟩ := finish_linked finalS
  obtain ⟨_, resultT⟩ := finish_linked finalT
  have pathS := (enterS.append loopS).append exitS
  have pathT := (enterT.append loopT).append exitT
  refine ⟨_, _, _, ?_, pathS, pathT, finished pathS finalS resultS, finished pathT finalT resultT⟩
  simp only [List.length_append, headSize, bodySize, Nat.sub_zero, tailSize, instructionBound]
  omega

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu c.n
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick s := env.memory.accesses tick s trivial
  result := ReferenceResult
  stepBound := fun c => instructionBound c.n
  scheduled := scheduled
  costed := fun {base} c env _ events out cost =>
    scheduled c env events out ∧ cost = events.length
  samePublic := SamePublic

namespace kzg_shift_vals

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, _, bound, path, small⟩ := serial c.borrowed
    obtain ⟨_, run, result, owned⟩ := restore_ambient c path small
    obtain ⟨out, scheduled, effects, permitted⟩ := realize c env run result owned
    exact ⟨out, trace, scheduled, bound.le, exact_reference effects,
      fun e seen access member => (List.mem_singleton.mp member).symm ▸ permitted e seen⟩
  · intro base c d envS envT same _
    have smallPublic : SamePublic c.borrowed d.borrowed :=
      ⟨same.n, same.stack, same.values, same.countPointer, same.factor, same.link⟩
    obtain ⟨_, _, trace, _, pathS, pathT, valueS, valueT⟩ := paired smallPublic
    obtain ⟨_, realS, effectsS, ownedS⟩ := restore_ambient c pathS valueS
    obtain ⟨_, realT, effectsT, ownedT⟩ := restore_ambient d pathT valueT
    obtain ⟨outS, runS, _, _⟩ := realize c envS realS effectsS ownedS
    obtain ⟨outT, runT, _, _⟩ := realize d envT realT effectsT ownedT
    exact ⟨outS, outT, trace, trace.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

theorem fpcr_preserved {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out trace, FramedSchedule (imageAt base) env.memory modelStep (modelEnvironment env.memory) 0
      ⟨c.cpu, env.fpcr⟩ trace ⟨out, env.fpcr⟩ ∧ trace.length ≤ 459 * c.n + 29 ∧ ReferenceResult c out := by
  obtain ⟨out, trace, run, cost, result, _⟩ :=
    (show specification.Complete from equal.referenceAndSafety) c env
  exact ⟨out, trace, run, cost, result⟩


#print axioms equal

end kzg_shift_vals
end Crypto.Kzg.ShiftVals.ARM64
