import Proofs.KzgVerifyBlobKzgProof.ParseResult
import Proofs.KzgVerifyBlobKzgProof.RISCVParseSite

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data)

open Crypto.Kzg.VerifyBlobKzgProof (PolynomialAt ParseResult)
open Crypto.Kzg.ComputeCells (fields)

theorem SerialResult.parsed {base : Addr} {c : Invocation base} {l : Layout} {v : Input}
    {t : CPU} {es} (h : SerialResult c t es) (eq : inputs c = fields v.blob)
    (out : outputArea c.cpu c.n = l.poly) :
    ParseResult l v t.mem (t.reg 10#5) := by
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

end Crypto.Kzg.BlobToPoly.RISCV64
