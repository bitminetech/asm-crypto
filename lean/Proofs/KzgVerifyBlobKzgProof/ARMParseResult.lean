import Proofs.KzgVerifyBlobKzgProof.ParseResult
import Proofs.KzgVerifyBlobKzgProof.ARMParseSite

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State Program)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromDigest (radixSquared)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data)

open Crypto.Kzg.VerifyBlobKzgProof (PolynomialAt ParseResult)
open Crypto.Kzg.ComputeCells (fields)

theorem SerialResult.parsed {base : Word} {c : Invocation base} {l : Layout} {v : Input}
    {t : State} {es} (h : SerialResult c t es) (eq : inputs c = fields v.blob)
    (out : outputArea c.cpu c.n = l.poly) :
    ParseResult l v t.mem (t.readReg64 .x0) := by
  have value := h.status.trans (congrArg BlobToPoly.status eq)
  refine ⟨value,?_⟩
  intro ok
  apply PolynomialAt.of_parse (value.symm.trans ok)
  intro j hj
  have written : outputs c = writtenPrefix (fields v.blob) := congrArg writtenPrefix eq
  rw [← written] at hj ⊢
  have filled := h.output.filled j hj
  rw [← out]
  exact filled

#print axioms SerialResult.parsed

end Crypto.Kzg.BlobToPoly.ARM64
