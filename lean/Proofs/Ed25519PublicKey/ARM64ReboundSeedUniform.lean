import Proofs.Ed25519PublicKey.ARM64ReboundSeedPhysical
import Proofs.SHA512Blocks.ARM64OrdinaryUniform

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Baseline (Authority)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Blocks.ARM64.Caller

private theorem publicSeedCall {base : Word} {s t : Arm64.State} {a b : Vector UInt8 32}
    {authA authB : Authority}
    (admittedA : CallerEntry base s (seedDescriptor a) 56 authA)
    (admittedB : CallerEntry base t (seedDescriptor b) 56 authB)
    (grantsA : PhysicalSeedGrants base s a) (grantsB : PhysicalSeedGrants base t b)
    (sp : s.sp = t.sp) (descriptor : s.readReg64 .x0 = t.readReg64 .x0)
    (digest : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    (physicalSeedCall admittedA grantsA).PubliclyAgrees (physicalSeedCall admittedB grantsB) := by
  exact ⟨sp, descriptor, digest, link, rfl, rfl, by simp [physicalSeedCall, seedDescriptor]⟩

set_option maxRecDepth 8192 in
theorem physicalSeed_uniform {base : Word} {s t : Arm64.State} {a b : Vector UInt8 32}
    {authA authB : Authority}
    (admittedA : CallerEntry base s (seedDescriptor a) 56 authA)
    (admittedB : CallerEntry base t (seedDescriptor b) 56 authB)
    (grantsA : PhysicalSeedGrants base s a) (grantsB : PhysicalSeedGrants base t b)
    (sp : s.sp = t.sp) (descriptor : s.readReg64 .x0 = t.readReg64 .x0)
    (digest : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ (events : List InstructionObservation) (outS outT : Arm64.State),
      ParentSeedResult s outS a events ∧ ParentSeedResult t outT b events ∧
      (∀ p, ¬(callMemory base s 56).scope.exclusive p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(callMemory base t 56).scope.exclusive p → outT.mem.cells p = t.mem.cells p) ∧
      events.length ≤ 35200 := by
  have agreement := publicSeedCall admittedA admittedB grantsA grantsB sp descriptor digest link
  obtain ⟨events, traceA, traceB, bound⟩ := ordinaryWrapper_uniform _ _ agreement
  obtain ⟨outS, ranA, sharedA⟩ := physicalSeedReplay admittedA grantsA traceA
  obtain ⟨outT, ranB, sharedB⟩ := physicalSeedReplay admittedB grantsB traceB
  have sized : (physicalSeedCall admittedA grantsA).message.bytes.size / 128 = 0 := by
    simp [physicalSeedCall, seedDescriptor]
  simp only [sized, Nat.mul_zero, Nat.zero_add] at bound
  exact ⟨events, outS, outT, ranA, ranB, sharedA, sharedB, bound⟩

end Crypto.Ed25519.PublicKey.ARM64
