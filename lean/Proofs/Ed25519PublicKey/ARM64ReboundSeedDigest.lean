import Proofs.SHA512Blocks.ARM64OrdinaryResult
import Proofs.SHA512Blocks.SeedDigestAgreement

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.Baseline (Authority)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ARM64.Imported (InstructionObservation)

def seedDescriptor (seed : Vector UInt8 32) : ByteList :=
  ⟨56, 24, ⟨seed.toArray⟩⟩

def reboundSeedCall (base : Word) (state : Arm64.State) (seed : Vector UInt8 32)
    (authority : Authority) (admitted : CallerEntry base state (seedDescriptor seed) 56 authority) :
    Invocation base :=
  ⟨state, seedDescriptor seed, 56, authority, admitted, none⟩

structure ReboundSeedResult {base : Word} (call : Invocation base) (seed : Vector UInt8 32) : Prop where
  path : LinkedPath call.view call.out
  abi : OrdinaryABI call.view call.out
  digest : ∀ i : Fin 64, call.out.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (hashSeed seed)[i.val].toBitVec

set_option maxRecDepth 8192 in
theorem reboundSeed_withModel (base : Word) (state : Arm64.State) (seed : Vector UInt8 32)
    (authority : Authority) (admitted : CallerEntry base state (seedDescriptor seed) 56 authority)
    (model : Option (PLift (PhysicalImage (callMemory base state 56) (seedDescriptor seed) state.mem))) :
    ReboundSeedResult (⟨state, seedDescriptor seed, 56, authority, admitted, model⟩ : Invocation base) seed := by
  let call : Invocation base := ⟨state, seedDescriptor seed, 56, authority, admitted, model⟩
  have replay := ordinaryWrapper_replays call
  refine ⟨replay.path, ordinaryABI call, fun i => ?_⟩
  have reference : Crypto.Reference.SHA512Digest.hash call.message.bytes.data = hashSeed seed :=
    Crypto.SHA512Blocks.seedDigestAgreement seed
  exact (replay.digest i).trans (congrArg (fun value : Vector UInt8 64 => value[i.val].toBitVec) reference)

theorem reboundSeed_replays (base : Word) (state : Arm64.State) (seed : Vector UInt8 32)
    (authority : Authority) (admitted : CallerEntry base state (seedDescriptor seed) 56 authority) :
    ReboundSeedResult (reboundSeedCall base state seed authority admitted) seed :=
  reboundSeed_withModel base state seed authority admitted none

end Crypto.Ed25519.PublicKey.ARM64
