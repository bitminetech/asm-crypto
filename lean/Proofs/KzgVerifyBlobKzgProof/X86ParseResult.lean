import Proofs.KzgVerifyBlobKzgProof.ParseResult
import Proofs.KzgVerifyBlobKzgProof.X86ParseSite

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict restrict_scoped)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data)

open Crypto.Kzg.VerifyBlobKzgProof (PolynomialAt ParseResult)
open Crypto.Kzg.ComputeCells (fields)

theorem SerialResult.parsed {base : Val} {c : Invocation base} {l : Layout} {v : Input}
    {t : Cpu} {es} (h : SerialResult c t es) (eq : inputs c = fields v.blob)
    (out : outputArea c.cpu c.n = l.poly) :
    ParseResult l v (Crypto.X86_64.byteView t.mem) (t.regs.get .rax) := by
  have value := h.status.trans (congrArg BlobToPoly.status eq)
  refine ⟨value,?_⟩
  intro ok
  apply PolynomialAt.of_parse (value.symm.trans ok)
  intro j hj
  have written : outputs c = writtenPrefix (fields v.blob) := congrArg writtenPrefix eq
  rw [← written] at hj ⊢
  have filled := h.output.filled j hj
  rw [← out]
  have view (m : X86.Mem) (p : Address) :
      Crypto.P256.ModAdd.X86_64.readLimbs m p =
      Crypto.P256.ModAdd.ARM64.readLimbs (Crypto.X86_64.byteView m) p := by
    simp only [Crypto.P256.ModAdd.X86_64.readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs]
  rw [view] at filled
  exact filled

#print axioms SerialResult.parsed

end Crypto.Kzg.BlobToPoly.X86_64
