import Proofs.KzgRootsOfUnity.ARMSetup
import Proofs.KzgRootsOfUnity.ARMPreludeTrace
import Proofs.KzgRootsOfUnity.ARMGeneratorTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 1200000 in
theorem setup_paired {base : Word} {s t u v : State} {k : Nat}
    (a : Invocation base s (2 ^ k)) (b : Invocation base t (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32) (stack : s.sp = t.sp)
    (left : SetupFacts base s u k) (right : SetupFacts base t v k) :
    ∃ trace, trace.length ≤ 272 ∧ LinkedExecution (imageAt base) s trace u ∧
      LinkedExecution (imageAt base) t trace v := by
  obtain ⟨startA, preA, _, genA, genEqA, linkA, endA⟩ := left.phases
  obtain ⟨startB, preB, _, genB, genEqB, linkB, endB⟩ := right.phases
  have imageA := a.loaded .roots (.inl rfl)
  have imageB := b.loaded .roots (.inl rfl)
  have enterA := enter_with_events a.save_grants a.pc imageA a.live
  have enterB := enter_with_events b.save_grants b.pc imageB b.live
  have first := entry_events a.save_grants b.save_grants (a.pc.trans b.pc.symm) stack
  have ⟨pcA, spA, _, _, _, orderA⟩ := enter_state (s := s)
  have ⟨pcB, spB, _, _, _, orderB⟩ := enter_state (s := t)
  have localStack : locals s = locals t := congrArg (· - 160#64) stack
  have internalStack : (enterState s).sp = (enterState t).sp := spA.trans (localStack.trans spB.symm)
  have preTrace := prelude_events lower upper (orderA.trans a.input) (orderB.trans b.input)
    (pcA.trans (congrArg (· + 0x28#64) a.pc))
    (pcB.trans (congrArg (· + 0x28#64) b.pc))
    internalStack (a.prelude_grants enterA) (b.prelude_grants enterB)
  have prefixA := enterA.append preA.canonical
  have prefixB := enterB.append preB.canonical
  obtain ⟨callA, _, _⟩ := from_u64_site preA.pc (prefixA.keeps_code imageA) preA.live
  obtain ⟨callB, _, _⟩ := from_u64_site preB.pc (prefixB.keeps_code imageB) preB.live
  have readyStack : startA.sp = startB.sp := preA.stack.trans (internalStack.trans preB.stack.symm)
  have edge : instructionObservation fromU64Call startA = instructionObservation fromU64Call startB :=
    call_observation_public _ (preA.pc.trans preB.pc.symm) readyStack
  have same : Crypto.Kzg.FrFromU64.ARM64.SamePublic genA genB := by
    refine ⟨?_, ?_, linkA.trans linkB.symm⟩
    · rw [genEqA, genEqB]
      exact readyStack
    · rw [Crypto.Kzg.FrFromU64.ARM64.outputRegion, Crypto.Kzg.FrFromU64.ARM64.outputRegion, genEqA, genEqB]
      change startA.readReg64 .x0 = startB.readReg64 .x0
      rw [preA.arg, preB.arg, internalStack]
  obtain ⟨trace, bounded, childA, childB⟩ := generator_paired genA genB same
  rw [← endA, genEqA] at childA
  rw [← endB, genEqB] at childB
  have seriesA := (prefixA.append callA).append childA
  have seriesB := (prefixB.append callB).append childB
  rw [← first, ← preTrace, ← edge] at seriesB
  refine ⟨_, ?_, seriesA, seriesB⟩
  simp only [List.length_append, List.length_singleton, preludeTrace, preludePrefixTrace,
    Crypto.HMACSHA256.ARM64.decodedEvents_length]
  simp only [show enterCode.length = 10 from rfl, show orderCode.length = 4 from rfl,
    show exponentLoad.length = 3 from rfl, show exponentShift.length = 10 from rfl,
    show writeExponent.length = 2 from rfl, show prepareGenerator.length = 2 from rfl]
  omega

end Crypto.Kzg.RootsOfUnity.ARM64
