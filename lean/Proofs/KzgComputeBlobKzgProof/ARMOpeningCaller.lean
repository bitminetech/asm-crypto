import Proofs.KzgComputeBlobKzgProof.ARMOpeningData
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Arm64 (State)

variable {rom : Region → Prop} {base : Word} {s u v : State} {size : Nat} {c : Invocation rom base s size}

namespace Opening

variable {st : TrustedSetup} (e : Opening c st u)

include e in
theorem route : Delegated (scope rom base s size) (openingScope c u) :=
  opening_route e.call e.args

include e in
theorem link : Crypto.Kzg.ProofImpl.ARM64.Link (openingContext c u) := by
  exact ⟨beq_iff_eq.mpr (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask e.call.align)⟩

noncomputable def caller : Crypto.Kzg.ProofImpl.ARM64.Call (openingBase base) where
  cpu := u
  pc := e.args.pc
  rom := openingROM c u
  linearROM := rom
  setup := st
  disjoint := opening_apart e.call e.args
  invocation := ⟨⟨opening_ready e.call e.args e.image,e.call.live,e.image.image,
    e.valid,e.installed,e.image.mulCode⟩,e.link,e.image.placed⟩

noncomputable def context (env : Environment rom base s size) (tick : Nat) : e.caller.Environment :=
  Crypto.Kzg.ComputeCells.ARM64.nested env tick e.route

end Opening
#print axioms Opening.caller

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
