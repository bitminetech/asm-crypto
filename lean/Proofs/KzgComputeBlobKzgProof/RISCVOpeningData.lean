import Proofs.KzgComputeBlobKzgProof.RISCVOpeningImage
import Proofs.KzgComputeBlobKzgProof.RISCVPair
import Proofs.KzgComputeBlobKzgProof.Restricted
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort

variable {rom : Region → Prop} {base : Addr} {s u v : CPU} {size : Nat} {c : Invocation rom base s size}

structure Opening (c : Invocation rom base s size) (st : TrustedSetup) (u : CPU) : Prop where
  call : AtCall c u
  args : OpeningArgs base s u size
  before : Intact c u
  loaded : OpeningLoaded c
  setup : Setup (buffers s size) st u.mem
  parsed : Parsed (buffers s size) (source s) u.mem
  scalar : Decoded (buffers s size) (source s) (commitmentBytes s) u.mem

namespace Opening
variable {st : TrustedSetup} (e : Opening c st u)

include e

theorem image : Crypto.Kzg.ProofImpl.RISCV64.PointImage rom (openingContext c u) (openingROM c u) :=
  (e.loaded u e.call.fixed e.args).1

theorem req : (openingContext c u).req = (buffers s size).opening :=
  opening_request (u := u) e.args

theorem valid : Crypto.Kzg.ProofImpl.RISCV64.ValidPoint (openingContext c u) := by
  unfold Crypto.Kzg.ProofImpl.RISCV64.ValidPoint
  rw [e.req]
  exact clipped_inputs (openingScope c u) (e.parsed.inputs e.scalar)

theorem installed : (openingContext c u).req.Setup st (Crypto.Kzg.ProofImpl.RISCV64.view (openingContext c u).entry) := by
  rw [e.req]
  exact clipped_setup (openingScope c u) e.setup.opening

theorem point : Crypto.Kzg.ProofImpl.RISCV64.point (openingContext c u) = (buffers s size).opening.eval.atZ u.mem := by
  unfold Crypto.Kzg.ProofImpl.RISCV64.point
  rw [e.req]
  exact clipped_point (openingScope c u) _ u.mem

theorem polynomial : (openingContext c u).req.eval.polynomial (Crypto.Kzg.ProofImpl.RISCV64.view (openingContext c u).entry) =
    (buffers s size).opening.eval.polynomial u.mem := by
  rw [e.req]
  exact clipped_poly (openingScope c u) _ u.mem

end Opening

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
