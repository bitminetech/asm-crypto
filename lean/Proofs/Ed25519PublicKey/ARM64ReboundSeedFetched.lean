import Proofs.Ed25519PublicKey.ARM64ReboundSeedInParent
import Proofs.Ed25519PublicKey.ARM64ReboundExpandPrefix

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.Baseline (Authority)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.ARM64.Imported (CPUProjection InstructionObservation projection_read64 projection_sp
  projection_pc caller_region_contains_offset SameOctetsOn observedAccessEvent DataAccess)

set_option maxRecDepth 8192 in
theorem reboundSeed_inParentAtFetches (base : Word) (state : Arm64.State) (seed : Vector UInt8 32)
    (authority : Authority) (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (refines : let call := reboundSeedCall base state seed authority admitted
      DataPermissionRefines call.memory.scope.protected call.view.mem state.mem)
    (fetches : let call := reboundSeedCall base state seed authority admitted
      ∀ events, LinkedReplay call.view events call.out →
        ∀ e ∈ events, ∀ j < 4, (state.mem.perm (e.pc + BitVec.ofNat 64 j)).x = true) :
    ∃ (events : List InstructionObservation) (out : Arm64.State), ParentSeedResult state out seed events := by
  let call := reboundSeedCall base state seed authority admitted
  have result := reboundSeed_replays base state seed authority admitted
  obtain ⟨events, path⟩ := result.path
  have cpu : CPUProjection call.view = CPUProjection state := rfl
  obtain ⟨out, real, registers, bytes⟩ := path.refinedAtFetches call.scoped state cpu refines (fetches events path)
  refine ⟨events, out, ⟨real, abi_of_projection cpu registers result.abi, ?_⟩⟩
  intro i
  have slot := caller_region_contains_offset _ admitted.memory.digestValid i.val i.isLt
  exact (bytes.octets _ (.inr (.inl slot))).symm.trans (result.digest i)

set_option maxRecDepth 8192 in
theorem reboundSeed_inParentAtAccesses (base : Word) (state : Arm64.State) (seed : Vector UInt8 32)
    (authority : Authority) (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (initial : let call := reboundSeedCall base state seed authority admitted
      SameOctetsOn call.memory.scope.protected call.view.mem state.mem)
    (fetches : let call := reboundSeedCall base state seed authority admitted
      ∀ events, LinkedReplay call.view events call.out →
        ∀ e ∈ events, ∀ j < 4, (state.mem.perm (e.pc + BitVec.ofNat 64 j)).x = true)
    (data : let call := reboundSeedCall base state seed authority admitted
      ∀ events, LinkedReplay call.view events call.out →
        ∀ e ∈ events, ∀ a ∈ e.accesses, a.Allowed state.mem) :
    ∃ (events : List InstructionObservation) (out : Arm64.State), ParentSeedResult state out seed events ∧
      ∀ p, ¬(callMemory base state 56).scope.exclusive p → out.mem.cells p = state.mem.cells p := by
  let call := reboundSeedCall base state seed authority admitted
  have result := reboundSeed_replays base state seed authority admitted
  obtain ⟨events, path⟩ := result.path
  have cpu : CPUProjection call.view = CPUProjection state := rfl
  obtain ⟨out, real, registers, bytes⟩ := path.refinedAtAccesses call.scoped state cpu initial
    (fetches events path) (data events path)
  have digest (i : Fin 64) : out.mem.read8 (state.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
    have slot := caller_region_contains_offset _ admitted.memory.digestValid i.val i.isLt
    exact (bytes _ (.inr (.inl slot))).symm.trans (result.digest i)
  refine ⟨events, out, ⟨real, abi_of_projection cpu registers result.abi, digest⟩, fun p outside => ?_⟩
  apply real.frame p
  intro e seen writes
  exact outside (path.borrowed_accesses call.scoped e seen |>.2.1 p writes)

end Crypto.Ed25519.PublicKey.ARM64
