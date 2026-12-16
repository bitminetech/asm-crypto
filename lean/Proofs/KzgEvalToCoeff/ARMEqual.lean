import Proofs.KzgEvalToCoeff.ARMSafety
import Proofs.KzgEvalToCoeff.ARMRootPair
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.EvalToCoeff.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (CPUProjection InstructionObservation ModeledCPUABI observedAccessEvent
  nonvolatile read8_of_cell projection_read64)
open Crypto.KzgBitReversal (Index address address_in_arena)
open Crypto.HMACSHA256.ARM64 (savedRegister frameReturnEvents)
open Crypto.HMACSHA256 (BorrowedNative)

theorem Scheduled.public_trace {base : Word} {a b : Call base}
    {envA : Ambient a} {envB : Ambient b} {inner traceA traceB : List InstructionObservation} {outA outB : State}
    (shared : PublicCall a b) (left : Scheduled a envA inner traceA outA) (right : Scheduled b envB inner traceB outB) :
    traceA = traceB := by
  cases left with
  | @phases initialA rootsA prepareA revA setupA finishA entryA middleA revEntryA reversedA uA afterA outA firstA rootA wrapperA reverseA thirdA launchA transformA boundA lastA =>
    cases right with
    | @phases initialB rootsB prepareB revB setupB finishB entryB middleB revEntryB reversedB uB afterB outB firstB rootB wrapperB reverseB thirdB launchB transformB boundB lastB =>
      rw [firstA.trace, firstB.trace, wrapperA.trace, wrapperB.trace, reverseA.observations, reverseB.observations,
        thirdA.trace, thirdB.trace, lastA.trace, lastB.trace, rootA.stack, rootB.stack]
      have regA := reversal_entry_registers rootA.pc
      have regB := reversal_entry_registers rootB.pc
      have cpuA : CPUProjection reverseA.admission.call.cpu = CPUProjection (reversalEntry base middleA) :=
        (congrArg CPUProjection reverseA.admission.cpu).trans wrapperA.cpu.symm
      have cpuB : CPUProjection reverseB.admission.call.cpu = CPUProjection (reversalEntry base middleB) :=
        (congrArg CPUProjection reverseB.admission.cpu).trans wrapperB.cpu.symm
      have argsA (r : Arm64.Reg) : reverseA.admission.call.cpu.readReg64 r = (reversalEntry base middleA).readReg64 r := by
        simpa only [projection_read64] using congrArg (·.readReg64 r) cpuA
      have argsB (r : Arm64.Reg) : reverseB.admission.call.cpu.readReg64 r = (reversalEntry base middleB).readReg64 r := by
        simpa only [projection_read64] using congrArg (·.readReg64 r) cpuB
      have pointerA := (argsA .x0).trans (regA.2.2.1.trans
        ((rootA.saved ⟨2, by decide⟩).trans (roots_entry_registers base a.cpu).2.2.2.2.1))
      have pointerB := (argsB .x0).trans (regB.2.2.1.trans
        ((rootB.saved ⟨2, by decide⟩).trans (roots_entry_registers base b.cpu).2.2.2.2.1))
      have pcA : reverseA.admission.call.cpu.pc = reversalBase base := (congrArg State.pc cpuA).trans regA.1
      have pcB : reverseB.admission.call.cpu.pc = reversalBase base := (congrArg State.pc cpuB).trans regB.1
      have spA : reverseA.admission.call.cpu.sp = localStack a.cpu :=
        (congrArg State.sp cpuA).trans (regA.2.1.trans rootA.stack)
      have spB : reverseB.admission.call.cpu.sp = localStack b.cpu :=
        (congrArg State.sp cpuB).trans (regB.2.1.trans rootB.stack)
      have reverseTrace : Crypto.KzgBitReversal.ARM64.physicalTrace reverseA.admission.call =
          Crypto.KzgBitReversal.ARM64.physicalTrace reverseB.admission.call := by
        simp only [Crypto.KzgBitReversal.ARM64.physicalTrace,
          pcA, pcB, spA, spB,
          pointerA, pointerB, (argsA .x1).trans regA.2.2.2.1, (argsB .x1).trans regB.2.2.2.1,
          (argsA .x2).trans regA.2.2.2.2.1, (argsB .x2).trans regB.2.2.2.2.1,
          (argsA .lr).trans regA.2.2.2.2.2.1, (argsB .lr).trans regB.2.2.2.2.2.1,
          reverseA.admission.bits, reverseA.admission.stride, reverseB.admission.bits, reverseB.admission.stride,
          localStack, shared.stack, shared.destination]
      have before := congrArg (rootsWrapperTrace base) shared.stack
      have roots := paired_roots_trace rootA rootB shared.stack shared.roots
      have prepare := congrArg (fun sp => reversalWrapperTrace base (sp - 96#64)) shared.stack

      have setup : fftWrapperTrace base reversedA.sp = fftWrapperTrace base reversedB.sp := by
        rw [(reverseA.arguments rootA).2.1,(reverseB.arguments rootB).2.1]
        simp only [localStack,shared.stack]
      have finish : frameReturnEvents (base + 88#64) (localStack a.cpu) 96 (a.cpu.readReg64 .lr) =
          frameReturnEvents (base + 88#64) (localStack b.cpu) 96 (b.cpu.readReg64 .lr) := by
        simp only [localStack, shared.stack, shared.link]
      exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append
        (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append before roots) prepare) reverseTrace)
        setup) rfl) finish

theorem paired_scheduled {base : Word} {a b : Call base}
    (envA : Ambient a) (envB : Ambient b) (shared : PublicCall a b) :
    ∃ trace x y inner, Scheduled a envA inner trace x ∧ Scheduled b envB inner trace y := by
  obtain ⟨_, startA, firstA⟩ := a.ready.first_call envA.memory
  obtain ⟨_, rootsA, rootA⟩ := a.ready.run_roots envA.memory _ firstA.cpu firstA.cells
  obtain ⟨_, prepA, wrapperA⟩ := rootA.reversal_wrapper
  obtain ⟨_, reverseA, ⟨revA⟩⟩ := rootA.run_reversal wrapperA envA.fpcr
  obtain ⟨uA, setupA, thirdA⟩ := revA.fft_wrapper rootA
  let launchA : Launch a.ready envA.memory uA
      (startA.length + rootsA.length + prepA.length + reverseA.length + setupA.length) envA.fpcr :=
    ⟨thirdA.handoff firstA rootA revA,a.image⟩
  obtain ⟨_, startB, firstB⟩ := b.ready.first_call envB.memory
  obtain ⟨_, rootsB, rootB⟩ := b.ready.run_roots envB.memory _ firstB.cpu firstB.cells
  obtain ⟨_, prepB, wrapperB⟩ := rootB.reversal_wrapper
  obtain ⟨_, reverseB, ⟨revB⟩⟩ := rootB.run_reversal wrapperB envB.fpcr
  obtain ⟨uB, setupB, thirdB⟩ := revB.fft_wrapper rootB
  let launchB : Launch b.ready envB.memory uB
      (startB.length + rootsB.length + prepB.length + reverseB.length + setupB.length) envB.fpcr :=
    ⟨thirdB.handoff firstB rootB revB,b.image⟩
  obtain ⟨_,_,inner,runA,runB,limit⟩ := launchA.pair launchB
    (by simp only [fftFrame,localStack,shared.stack])
    (by simp only [args,shared.destination,shared.roots])
  obtain ⟨outA,finishA,lastA⟩ := runA.finish launchA (revA.finish_ready rootA)
    (fun p h => (thirdA.cells p (.inr (.inl (a.ready.saved_inside p h)))).symm)
  have pathA : Scheduled a envA inner
      ((((((startA ++ rootsA) ++ prepA) ++ reverseA) ++ setupA) ++ inner) ++ finishA) outA :=
    .phases firstA rootA wrapperA revA thirdA launchA runA limit lastA
  obtain ⟨outB,finishB,lastB⟩ := runB.finish launchB (revB.finish_ready rootB)
    (fun p h => (thirdB.cells p (.inr (.inl (b.ready.saved_inside p h)))).symm)
  have pathB : Scheduled b envB inner
      ((((((startB ++ rootsB) ++ prepB) ++ reverseB) ++ setupB) ++ inner) ++ finishB) outB :=
    .phases firstB rootB wrapperB revB thirdB launchB runB limit lastB
  have same := Scheduled.public_trace shared pathA pathB
  rw [← same] at pathB
  exact ⟨_,outA,outB,inner,pathA,pathB⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Ambient
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {base} c => Result base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Execution c env trace out
  costed := fun {_} c env profile trace out cost => Execution c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_eval_to_coeff

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,inner,ran,_⟩ := paired_scheduled env env ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨bound, value, safe⟩ := ran.safe
    exact ⟨out, trace, ⟨inner,ran⟩, bound, value, fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ safe item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨trace,x,y,inner,left,right⟩ := paired_scheduled envA envB shared
    exact ⟨x,y,trace,(trace.map profile).sum,⟨⟨inner,left⟩,rfl⟩,⟨⟨inner,right⟩,rfl⟩⟩

#print axioms equal
end kzg_eval_to_coeff
end Crypto.Kzg.EvalToCoeff.ARM64
