import Proofs.KzgComputeBlobKzgProof.X86OpeningData
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat} {c : Invocation rom profile base s size}

namespace Opening

variable {st : TrustedSetup} (e : Opening c st u)

include e in
theorem route : Delegated (scope rom profile base s size) (openingScope c u) :=
  opening_route e.call e.args

include e in
theorem link : Crypto.Kzg.ProofImpl.X86_64.Link (openingContext c u) := by
  have atLink (i : Nat) (hi : i < 8) :
      (incoming u).Contains (u.regs.get .rsp + BitVec.ofNat 64 i) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ e.call.incoming_valid i hi
  refine ⟨e.call.link,?_,?_⟩
  · exact fun i hi => c.readable _ (.inr (.inl (e.call.parent.link_inside e.call.stack _ (atLink i hi))))
  · exact fun i hi w => opening_apart e.call e.args _ w.2 (.inr (.inr (atLink i hi)))

noncomputable def platform : Crypto.Kzg.ProofImpl.X86_64.Platform (openingContext c u) where
  rom := openingROM c u
  separate := opening_apart e.call e.args
  held := e.image.held
  rights := {
    read := fun p hit => opening_covers c u p (c.permissions.read p hit)
    write := fun _ hit => hit.2
    exec := fun p hit => opening_covers c u p (c.permissions.exec p hit)
  }

noncomputable def caller : Crypto.Kzg.ProofImpl.X86_64.Caller (openingBase base) where
  ctx := openingContext c u
  pc := e.args.pc
  platform := e.platform
  linearROM := rom
  setup := st
  ready ext := by
    have placed := e.image.installation ((e.platform).session ext) rfl
    exact ⟨⟨opening_ready e.call e.args e.image,e.call.live,placed.1,e.valid,
      e.installed,e.image.mulCode,e.image.target,e.image.resume⟩,e.link,placed.2.1,placed.2.2⟩

noncomputable def context (env : Environment c) (tick : Nat) : e.caller.Environment :=
  Crypto.Kzg.ComputeCells.X86_64.nested env tick e.route

end Opening
#print axioms Opening.caller

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
