import Proofs.KzgInterpolate.X86Equal
import Proofs.KzgProofImpl.X86RootBudget

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.KzgBitReversal.X86_64 (domain_call_trace callCode)
open Crypto.Keccak256 (byteLength)


set_option maxRecDepth 36000
set_option maxHeartbeats 6000000

open private reverse_observation from Proofs.KzgInterpolate.X86PrefixPair
open private end_stack from Proofs.KzgInterpolate.X86PrefixPair

/-- Carry a single bound through both schedules, including the roots and FFT calls. -/
theorem bounded_scheduled {profile : Profile} {base : Val} {a b : Call profile base} (leftEnv : Environment a.ready) (rightEnv : Environment b.ready)
    (shared : PublicCall a b) :
    ∃ trace left right, Scheduled a leftEnv trace left ∧ Scheduled b rightEnv trace right ∧
      trace.length ≤ stepBound profile := by
  obtain ⟨firstA, memoryA, enterA⟩ := a.ready.first_call leftEnv
  obtain ⟨firstB, memoryB, enterB⟩ := b.ready.first_call rightEnv
  have sameBefore : firstA = firstB := enterA.tracePublic.trans ((congrArg (enterTrace profile base) shared.stack).trans enterB.tracePublic.symm)
  subst firstB
  have sameStack := a.ready.root_entry_stack.trans ((congrArg (· - 64#64) shared.stack).trans b.ready.root_entry_stack.symm)
  have sameInput := a.ready.root_entry_rdi.trans b.ready.root_entry_rdi.symm
  have sameDest := a.ready.root_entry_rsi.trans (shared.roots.trans b.ready.root_entry_rsi.symm)
  obtain ⟨serialA, serialB, rootTrace, rootBound, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.bounded_roots a.ready.native_roots.borrowed b.ready.native_roots.borrowed sameStack sameInput sameDest
  obtain ⟨midA, rootA⟩ := a.ready.schedule_roots leftEnv firstA.length memoryA enterA.cells resultA pathA
  obtain ⟨midB, rootB⟩ := b.ready.schedule_roots rightEnv firstA.length memoryB enterB.cells resultB pathB
  obtain ⟨callA, entryA, secondA⟩ := enterA.run_second rootA
  obtain ⟨callB, entryB, secondB⟩ := enterB.run_second rootB
  have midStack := rootA.middle_arguments.2.1.trans ((congrArg (· - 56#64) shared.stack).trans rootB.middle_arguments.2.1.symm)
  have sameCall := secondA.observe.trans ((congrArg (reversalTrace profile base) midStack).trans secondB.observe.symm)
  subst callB
  obtain ⟨bitA, reversedA, revA⟩ :=
    a.ready.run_reversal secondA.ready leftEnv (firstA.length + rootTrace.length + callA.length)
  obtain ⟨bitB, reversedB, revB⟩ :=
    b.ready.run_reversal secondB.ready rightEnv (firstA.length + rootTrace.length + callA.length)
  obtain ⟨_, traceA⟩ := revA.traceNative
  obtain ⟨_, traceB⟩ := revB.traceNative
  have sameBit := traceA.observations_eq.trans
    ((reverse_observation (c := a.ready) (d := b.ready) secondA.ready secondB.ready shared.stack shared.destination).trans
      traceB.observations_eq.symm)
  subst bitB
  obtain ⟨setupA,uA,thirdA⟩ := enterA.run_third rootA secondA revA a.image.target
  obtain ⟨setupB,uB,thirdB⟩ := enterB.run_third rootB secondB revB b.image.target
  have setupStack := (end_stack revA).trans ((congrArg (· - 56#64) shared.stack).trans (end_stack revB).symm)
  have sameSetup := thirdA.observe.trans ((congrArg (fftTrace profile base) setupStack).trans thirdB.observe.symm)
  subst setupB
  let lA : Launch a.ready leftEnv uA
      (firstA.length + rootTrace.length + callA.length + bitA.length + setupA.length) :=
    ⟨thirdA.handoff enterA rootA secondA revA,a.image⟩
  let lB : Launch b.ready rightEnv uB
      (firstA.length + rootTrace.length + callA.length + bitA.length + setupA.length) :=
    ⟨thirdB.handoff enterB rootB secondB revB,b.image⟩
  obtain ⟨outA,outB,inner,runA,runB,fftBound⟩ := lA.pair lB
    (by simp only [fftFrame,childStack,shared.stack]) (by simp only [args,shared.destination,shared.roots])
  exact ⟨_,outA,outB,.phases enterA rootA secondA revA thirdA lA runA,
    .phases enterB rootB secondB revB thirdB lB runB,
    bound _ _ _ _ enterA.tracePublic rootBound secondA.observe revA.bound thirdA.observe fftBound⟩

#print axioms bounded_scheduled
end Crypto.Kzg.Interpolate.X86_64
