import Proofs.Ed25519PublicKey.ARM64ReboundSeedDigest
import Proofs.SHA512Blocks.ARM64PermissionReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.Baseline (Authority)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.ARM64.Imported (CPUProjection InstructionObservation projection_read64 projection_sp
  projection_pc caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (savedRegister)

open Crypto.Keccak256 (logicalMemory logicalPermission CallMemory)

structure ParentSeedGrants (base : Word) (state : Arm64.State) (seed : Vector UInt8 32) : Prop where
  read : ∀ p, (callMemory base state 56).reads (seedDescriptor seed) p → (state.mem.perm p).r = true
  write : ∀ p, (callMemory base state 56).scope.exclusive p →
    ((state.mem.perm p).w && !(state.mem.perm p).x) = true
  execute : ∀ p, (callMemory base state 56).image.Contains p → (state.mem.perm p).x = true
  materialized : ∀ p, (callMemory base state 56).scope.protected p → state.mem.isLazyFree p = false

theorem parentSeed_refines {base : Word} {state : Arm64.State} {seed : Vector UInt8 32}
    {authority : Authority} (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (grants : ParentSeedGrants base state seed) :
    let call := reboundSeedCall base state seed authority admitted
    PermissionRefines call.memory.scope.protected call.view.mem state.mem := by
  exact ⟨fun _ _ => rfl, fun p _ readable => grants.read p (Crypto.Keccak256.read_bound readable),
    fun p _ writable => grants.write p (Crypto.Keccak256.write_bound writable),
    fun p _ executable => grants.execute p (Crypto.Keccak256.exec_bound executable), grants.materialized⟩

structure ParentSeedResult (s out : Arm64.State) (seed : Vector UInt8 32)
    (events : List InstructionObservation) : Prop where
  native : LinkedReplay s events out
  abi : OrdinaryABI s out
  digest : ∀ i : Fin 64, out.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (hashSeed seed)[i.val].toBitVec

theorem abi_of_projection {serial actual src realSrc : Arm64.State}
    (before : CPUProjection src = CPUProjection realSrc)
    (same : CPUProjection serial = CPUProjection actual) (abi : OrdinaryABI src serial) :
    OrdinaryABI realSrc actual := by
  have reg (r : Arm64.Reg) : serial.readReg64 r = actual.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun s : Arm64.State => s.readReg64 r) same
  have sp : serial.sp = actual.sp := by simpa only [projection_sp] using congrArg Arm64.State.sp same
  have pc : serial.pc = actual.pc := by simpa only [projection_pc] using congrArg Arm64.State.pc same
  have live : serial.status = actual.status := by
    have status := congrArg Arm64.State.status same
    exact status
  have srcSP : src.sp = realSrc.sp := by simpa only [projection_sp] using congrArg Arm64.State.sp before
  have srcReg (r : Arm64.Reg) : src.readReg64 r = realSrc.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun s : Arm64.State => s.readReg64 r) before
  exact ⟨sp.symm.trans (abi.stack.trans srcSP), pc.symm.trans (abi.returnPC.trans (srcReg _)),
    fun i => (reg _).symm.trans ((abi.saved i).trans (srcReg _)),
    (reg _).symm.trans abi.status, live.symm.trans abi.live⟩

set_option maxRecDepth 8192 in
theorem reboundSeed_inParent (base : Word) (state : Arm64.State) (seed : Vector UInt8 32)
    (authority : Authority) (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (refines : let call := reboundSeedCall base state seed authority admitted
      PermissionRefines call.memory.scope.protected call.view.mem state.mem) :
    ∃ (events : List InstructionObservation) (out : Arm64.State), ParentSeedResult state out seed events := by
  let call := reboundSeedCall base state seed authority admitted
  have result := reboundSeed_replays base state seed authority admitted
  obtain ⟨events, path⟩ := result.path
  have cpu : CPUProjection call.view = CPUProjection state := rfl
  obtain ⟨out, real, registers, bytes⟩ := path.refined call.scoped state cpu refines
  refine ⟨events, out, ⟨real, abi_of_projection cpu registers result.abi, ?_⟩⟩
  intro i
  have slot := caller_region_contains_offset _ admitted.memory.digestValid i.val i.isLt
  exact (bytes.octets _ (.inr (.inl slot))).symm.trans (result.digest i)

end Crypto.Ed25519.PublicKey.ARM64
