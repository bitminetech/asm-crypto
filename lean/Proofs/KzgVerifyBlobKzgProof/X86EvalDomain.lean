import Proofs.KzgVerifyBlobKzgProof.X86EvalRoots
import Proofs.KzgDomain.Qualified.X86Pair

set_option maxHeartbeats 4200000
set_option maxRecDepth 30000
set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.KzgBitReversal.X86_64 (domain_call_trace callCode)
open Crypto.Keccak256 (byteLength)

open private reverse_observation finish_observation end_stack from Proofs.KzgDomain.Qualified.X86Pair
open private total_bound enter_count second_count observation_length from Proofs.KzgDomain.Qualified.X86Correctness

theorem paired_bounded {profile : Profile} {base : Val} {a b : Call profile base} (leftEnv : Environment a.ready) (rightEnv : Environment b.ready)
    (shared : PublicCall a b) :
    ∃ trace left right, Scheduled a leftEnv trace left ∧ Scheduled b rightEnv trace right ∧ trace.length ≤ stepBound profile := by
  obtain ⟨firstA, memoryA, enterA⟩ := a.ready.first_call leftEnv
  obtain ⟨firstB, memoryB, enterB⟩ := b.ready.first_call rightEnv
  have sameBefore : firstA = firstB := enterA.tracePublic.trans ((congrArg (enterTrace base) shared.stack).trans enterB.tracePublic.symm)
  subst firstB
  have sameStack := a.ready.root_entry_stack.trans ((congrArg (· - 64#64) shared.stack).trans b.ready.root_entry_stack.symm)
  have sameInput := a.ready.root_entry_rdi.trans b.ready.root_entry_rdi.symm
  have sameDest := a.ready.root_entry_rsi.trans (shared.destination.trans b.ready.root_entry_rsi.symm)
  obtain ⟨serialA, serialB, rootTrace, bound, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.blob_roots a.ready.native_roots.borrowed b.ready.native_roots.borrowed sameStack sameInput sameDest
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
  obtain ⟨exitA, outA, finishA⟩ := enterA.run_finish rootA secondA revA
  obtain ⟨exitB, outB, finishB⟩ := enterB.run_finish rootB secondB revB
  have pcA := revA.result.abi.link.trans secondA.ready.link
  have pcB := revB.result.abi.link.trans secondB.ready.link
  have sameSP := (end_stack revA).trans ((congrArg (· - 56#64) shared.stack).trans (end_stack revB).symm)
  have sameExit : exitA = exitB := finishA.nativeTrace.trans
    ((finish_observation revA.result.abi.live revB.result.abi.live (pcA.trans pcB.symm) sameSP).trans
      finishB.nativeTrace.symm)
  subst exitB
  refine ⟨_, outA, outB, .phases enterA rootA secondA revA finishA, .phases enterB rootB secondB revB finishB, ?_⟩
  have firstSteps := (congrArg List.length enterA.tracePublic).trans (enter_count _ _)
  have prepSteps := (congrArg List.length secondA.observe).trans (second_count _ _ _)
  have finalSteps := (congrArg List.length finishA.nativeTrace).trans (observation_length _ _)
  exact total_bound firstSteps bound prepSteps revA.bound finalSteps

#print axioms paired_bounded

end Crypto.Kzg.Domain.Qualified.X86_64
