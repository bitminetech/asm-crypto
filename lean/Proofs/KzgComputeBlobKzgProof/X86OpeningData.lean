import Proofs.KzgComputeBlobKzgProof.X86OpeningImage
import Proofs.KzgComputeBlobKzgProof.X86Pair
import Proofs.KzgComputeBlobKzgProof.Restricted
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat} {c : Invocation rom profile base s size}

structure Opening (c : Invocation rom profile base s size) (st : TrustedSetup) (u : Cpu) : Prop where
  call : AtCall c u
  args : OpeningArgs base s u size
  before : Intact c u
  loaded : OpeningLoaded c
  setup : Setup (buffers s size) st (Crypto.X86_64.byteView u.mem)
  parsed : Parsed (buffers s size) (source s) (Crypto.X86_64.byteView u.mem)
  scalar : Decoded (buffers s size) (source s) (commitmentBytes s) (Crypto.X86_64.byteView u.mem)

namespace Opening
variable {st : TrustedSetup} (e : Opening c st u)

include e

theorem image : Crypto.Kzg.ProofImpl.X86_64.PointImage rom (openingContext c u) (openingROM c u) :=
  (e.loaded u e.call.fixed e.args)

theorem req : (openingContext c u).req = (buffers s size).opening :=
  opening_request (u := u) e.args

theorem valid : Crypto.Kzg.ProofImpl.X86_64.ValidPoint (openingContext c u) := by
  unfold Crypto.Kzg.ProofImpl.X86_64.ValidPoint
  rw [e.req]
  exact e.parsed.inputs e.scalar

theorem installed : (openingContext c u).req.Setup st (Crypto.Kzg.ProofImpl.X86_64.view (openingContext c u).entry) := by
  rw [e.req]
  exact e.setup.opening

theorem point : Crypto.Kzg.ProofImpl.X86_64.point (openingContext c u) = (buffers s size).opening.eval.atZ (Crypto.X86_64.byteView u.mem) := by
  unfold Crypto.Kzg.ProofImpl.X86_64.point
  rw [e.req]
  rfl

theorem polynomial : (openingContext c u).req.eval.polynomial (Crypto.Kzg.ProofImpl.X86_64.view (openingContext c u).entry) =
    (buffers s size).opening.eval.polynomial (Crypto.X86_64.byteView u.mem) := by
  rw [e.req]
  rfl

end Opening

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
