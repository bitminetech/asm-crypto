import Proofs.BlsFpSqrt.ARMStandardSquareChild
import Proofs.BlsFpMul.ARMStandardPath
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Cryptography.Bls (Fp)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFpMul.ARM64.StandardCall (resultAddr leftAddr rightAddr mulScope)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_read64)

def squareValue (s : State) : Nat :=
  let root := Fp.powNat (toFp (inputValue s)) exponent
  fromFp (root * root)

structure Squared {base : Address} (c : Invocation base) (before out : State) : Prop where
  pc : out.pc = base + 72#64
  stack : out.sp = candidateAt c.cpu
  destination : out.readReg64 .x19 = (outputArea c.cpu).base
  retainedInput : out.readReg64 .x20 = (inputArea c.cpu).base
  result : (readWords out.mem (squareArea c.cpu).base).value = squareValue c.cpu
  live : out.status = .Running
  frame : ∀ p, ¬(squareSpill c.cpu).Contains p → ¬(squareArea c.cpu).Contains p →
    out.mem.cells p = before.mem.cells p

structure SquareTrace {base : Address} (s : State) (events : List InstructionObservation) : Prop where
  observed : ∃ first child out,
    Crypto.Poly1305.ARM64.Replay (imageAt base .sqrt) s squareSetup first (runDecoded squareSetup s) ∧
    Crypto.Poly1305.ARM64.Replay (imageAt base .multiply) (narrowedSquare base s)
      Crypto.BlsFpMul.ARM64.stagedCode child out ∧
    events = (first ++ [instructionObservation squareCall (runDecoded squareSetup s)]) ++ child

theorem square_detailed {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events s) :
    ∃ out traces, LinkedExecution (imageAt base) s traces out ∧ Squared c s out ∧ SquareTrace (base := base) s traces := by
  obtain ⟨callTrace, setupReplay, call⟩ := square_call_detailed c pow (walk.keeps_code (c.loaded .sqrt))
  let child := squareInvocation c pow (walk.append call)
  obtain ⟨result, facts⟩ := Crypto.BlsFpMul.ARM64.StandardCall.serialFacts child
  obtain ⟨events, replay⟩ := Crypto.BlsFpMul.ARM64.StandardCall.pathOfRun child facts.running
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.multiply) replay
    Crypto.BlsFpMul.ARM64.StandardCall.allowedCode
  obtain ⟨actual, path, viewed, outside⟩ := restore_linked_path (scope := squareScope base s) linked (squareEntry s) rfl
  have answer := Crypto.BlsFpMul.ARM64.StandardCall.result_words child result (fun _ _ => rfl) facts.memory
  have value := facts.value
  have pc := facts.returnPC
  have stack := facts.abi.stack
  have saved19 := facts.abi.x18_to_x30 (19 : Fin 31) (by decide)
  have saved20 := facts.abi.x18_to_x30 (20 : Fin 31) (by decide)
  have live := facts.running
  rw [viewed] at answer pc stack saved19 saved20 live
  have h := square_entry s pow.pc
  have resultValue : (readWords actual.mem (squareArea c.cpu).base).value = squareValue c.cpu := by
    change readWords (view (squareScope base s) actual).mem (resultAddr (narrowedSquare base s)) = result at answer
    unfold resultAddr narrowedSquare at answer
    rw [view_reg, (square_pointers c pow).1, view_mem, mask_word] at answer
    rw [← answer] at value
    change (readWords actual.mem (squareArea c.cpu).base).value = _ at value
    change (readWords actual.mem (squareArea c.cpu).base).value = _
    rw [value]
    change Crypto.BlsFpMul.referenceValue
      (readWords (view (squareScope base s) (squareEntry s)).mem (leftAddr (view (squareScope base s) (squareEntry s)))).value
      (readWords (view (squareScope base s) (squareEntry s)).mem (rightAddr (view (squareScope base s) (squareEntry s)))).value = _
    unfold leftAddr rightAddr
    rw [view_reg, view_reg, (square_pointers c pow).2.1, (square_pointers c pow).2.2, view_mem, mask_word,
      (square_entry s pow.pc).memory, pow.value]
    exact (Crypto.BlsFpPow.encoded_product _ _).symm
  refine ⟨actual, _, call.append path, ⟨?_, ?_, ?_, ?_, resultValue, ?_, ?_⟩, ⟨_, _, _, setupReplay, replay, rfl⟩⟩
  · exact (view_pc _ _).symm.trans (pc.trans ((view_reg _ _ _).trans h.link))
  · exact (view_sp _ _).symm.trans (stack.trans ((view_sp _ _).trans (h.stack.trans pow.stack)))
  · exact (view_reg _ _ _).symm.trans (saved19.trans ((view_reg _ _ _).trans (h.destination.trans pow.destination)))
  · exact (view_reg _ _ _).symm.trans (saved20.trans ((view_reg _ _ _).trans (h.retainedInput.trans pow.retainedInput)))
  · exact (view_live _ _).symm.trans live
  · intro p noSp noOut
    have notExclusive : ¬(squareScope base s).exclusive p := by
      intro h
      exact h.elim (fun hit => noOut (square_output_region c pow ▸ hit))
        (fun hit => noSp (square_stack_region c pow ▸ hit))
    exact (outside p notExclusive).trans (congrArg (·.cells p) h.memory)
theorem square_completed {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events s) :
    ∃ out traces, LinkedExecution (imageAt base) s traces out ∧ Squared c s out := by
  obtain ⟨out, traces, path, result, _⟩ := square_detailed c pow walk
  exact ⟨out, traces, path, result⟩
end Crypto.BlsFpSqrt.ARM64.Standard
