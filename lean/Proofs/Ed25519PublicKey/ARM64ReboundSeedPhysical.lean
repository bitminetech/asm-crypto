import Proofs.Ed25519PublicKey.ARM64ReboundSeedFetched

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.Baseline (Authority)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.ARM64.Imported (CPUProjection InstructionObservation caller_read_of_bytes allPerm_true_iff
  fetchMem_some_canExec instructionObservation dataAccesses DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.ARM64 (execute)

structure PhysicalSeedGrants (base : Word) (s : Arm64.State) (seed : Vector UInt8 32) : Prop where
  image : PhysicalImage (callMemory base s 56) (seedDescriptor seed) s.mem
  readable : ∀ p, DirectRead (callMemory base s 56) (seedDescriptor seed) p → s.mem.canRead p 1 = true
  writable : ∀ p, (callMemory base s 56).scope.exclusive p →
    ((s.mem.perm p).w && !(s.mem.perm p).x) = true

private theorem physicalRead {base : Word} {s : Arm64.State} {seed : Vector UInt8 32}
    (grants : PhysicalSeedGrants base s seed) (p : Word)
    (read : ((restrictedImage (callMemory base s 56) (seedDescriptor seed) s.mem).perm p).r = true) :
    s.mem.canRead p 1 = true := by
  by_cases image : (callMemory base s 56).image.Contains p
  · exact restrictedImage_imageRead_refines image read
  · rw [restrictedImage_outsidePerm image] at read
    have used := Crypto.Keccak256.read_bound read
    exact grants.readable p (match used with
      | .inl header => .inl header
      | .inr (.inl bytes) => .inr (.inl bytes)
      | .inr (.inr (.inl frame)) => .inr (.inr frame)
      | .inr (.inr (.inr impossible)) => (image impossible).elim)

private theorem readonlyAtInitial {s out : Arm64.State} {events}
    (trace : LinkedReplay s events out) :
    ∀ e ∈ events, ∀ j < 4, (s.mem.perm (e.pc + BitVec.ofNat 64 j)).x = true := by
  induction trace with
  | nil => simp
  | @step s out i events image form live decoded fetched rest ih =>
    intro e present j fit
    rcases List.mem_cons.mp present with rfl | inside
    · exact (allPerm_true_iff _ _ _ _).mp (fetchMem_some_canExec image s.mem s.pc i fetched) j fit
    · rw [← linked_keeps_permissions form s]
      exact ih e inside j fit

private theorem stepDataAtStart {s out : Arm64.State} {events} (trace : LinkedReplay s events out) :
    ∀ e ∈ events, ∀ a ∈ e.accesses,
      if a.write then
        ∀ j < a.bytes, ((s.mem.perm (a.address + BitVec.ofNat 64 j)).w &&
          !(s.mem.perm (a.address + BitVec.ofNat 64 j)).x) = true
      else
        ∀ j < a.bytes, (s.mem.perm (a.address + BitVec.ofNat 64 j)).r = true := by
  induction trace with
  | nil => simp
  | @step s out i events image form live decoded fetched rest ih =>
    intro e hit a used
    rcases List.mem_cons.mp hit with rfl | inside
    · have allowed := linked_accesses form s rest.running a used
      cases isWrite : a.write
      · simp only [DataAccess.Allowed, isWrite, Bool.false_eq_true, if_false,
          Arm64.Memory.canRead, Bool.and_eq_true] at allowed
        exact (allPerm_true_iff _ _ _ _).mp allowed.1
      · simp only [DataAccess.Allowed, isWrite, if_true, Arm64.Memory.canWrite] at allowed
        exact (allPerm_true_iff _ _ _ _).mp allowed
    · have prior := ih e inside a used
      cases isWrite : a.write <;> simp only [isWrite, Bool.false_eq_true, if_false, if_true] at prior ⊢
      all_goals
        intro j fit
        rw [← linked_keeps_permissions form s]
        exact prior j fit

private theorem permissionsOnAccess {base : Word} {state : Arm64.State} {seed : Vector UInt8 32}
    {out : Arm64.State} {events : List InstructionObservation}
    (grants : PhysicalSeedGrants base state seed)
    (rights : Crypto.HMACSHA256.ARM64.ScopedPermissions (callMemory base state 56).scope
      (restrictedImage (callMemory base state 56) (seedDescriptor seed) state.mem))
    (trace : LinkedReplay {state with mem := restrictedImage (callMemory base state 56) (seedDescriptor seed) state.mem}
      events out) :
    ∀ e ∈ events, ∀ a ∈ e.accesses, a.Allowed state.mem := by
  intro e hit a used
  have word := stepDataAtStart trace e hit a used
  unfold DataAccess.Allowed
  cases isWrite : a.write
  · simp only [isWrite, Bool.false_eq_true, if_false] at word ⊢
    exact caller_read_of_bytes state.mem a.address a.bytes (fun j fit => physicalRead grants _ (word j fit))
  · simp only [isWrite, if_true] at word ⊢
    unfold Arm64.Memory.canWrite
    exact (allPerm_true_iff _ _ _ _).mpr (fun j fit => grants.writable _ (rights.write _ (word j fit)))

def physicalSeedCall {base : Word} {state : Arm64.State} {seed : Vector UInt8 32}
    {authority : Authority} (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (grants : PhysicalSeedGrants base state seed) : Invocation base :=
  ⟨state, seedDescriptor seed, 56, authority, admitted, some (PLift.up grants.image)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem physicalSeedReplay {base : Word} {state : Arm64.State} {seed : Vector UInt8 32}
    {authority : Authority} (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (grants : PhysicalSeedGrants base state seed) {events : List InstructionObservation}
    (path : LinkedReplay (physicalSeedCall admitted grants).view events (physicalSeedCall admitted grants).out) :
    ∃ out : Arm64.State, ParentSeedResult state out seed events ∧
      ∀ p, ¬(callMemory base state 56).scope.exclusive p → out.mem.cells p = state.mem.cells p := by
  let call := physicalSeedCall admitted grants
  have result := reboundSeed_withModel base state seed authority admitted (some (PLift.up grants.image))
  have cpu : CPUProjection call.view = CPUProjection state := rfl
  have readAll := readonlyAtInitial path
  have fetch (e : InstructionObservation) (hit : e ∈ events) (j : Nat) (fit : j < 4) :
      (state.mem.perm (e.pc + BitVec.ofNat 64 j)).x = true :=
    restrictedImage_execute (readAll e hit j fit)
  have data := permissionsOnAccess grants call.scoped path
  obtain ⟨out, real, registers, bytes⟩ := path.refinedAtAccesses call.scoped state cpu (fun _ _ => rfl) fetch data
  have digest (i : Fin 64) : out.mem.read8 (state.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
    have slot := caller_region_contains_offset _ admitted.memory.digestValid i.val i.isLt
    exact (bytes _ (.inr (.inl slot))).symm.trans (result.digest i)
  refine ⟨out, ⟨real, abi_of_projection cpu registers result.abi, digest⟩, fun p outside => ?_⟩
  apply real.frame p
  intro e seen writes
  exact outside (path.borrowed_accesses call.scoped e seen |>.2.1 p writes)

theorem reboundSeed_inPhysicalParent (base : Word) (state : Arm64.State) (seed : Vector UInt8 32)
    (authority : Authority) (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (grants : PhysicalSeedGrants base state seed) :
    ∃ (events : List InstructionObservation) (out : Arm64.State),
      ParentSeedResult state out seed events ∧
      ∀ p, ¬(callMemory base state 56).scope.exclusive p → out.mem.cells p = state.mem.cells p := by
  obtain ⟨events, trace⟩ := (reboundSeed_withModel base state seed authority admitted
    (some (PLift.up grants.image))).path
  obtain ⟨out, replayed⟩ := physicalSeedReplay admitted grants trace
  exact ⟨events, out, replayed⟩


end Crypto.Ed25519.PublicKey.ARM64
