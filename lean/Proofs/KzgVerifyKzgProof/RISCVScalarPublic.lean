import Proofs.KzgVerifyKzgProof.RISCVScalarSite
import Proofs.KzgVerifyKzgProof.RISCVBack
import Proofs.KzgVerifyKzgProof.RISCVScalarRun

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

theorem Launched.scalar_public (p : Entry l v base a) (q : Entry l v base b)
    (h : Launched l v base a s c) (g : Launched l v base b t c)
    (which : c.scalar) (same : Same a b)
    (w : Crypto.Kzg.BlobToPoly.RISCV64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s)
    (y : Crypto.Kzg.BlobToPoly.RISCV64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) t) :
    Crypto.Kzg.FrFromBytes.RISCV64.SamePublic (Crypto.Kzg.BlobToPoly.RISCV64.Parser.projected w) (Crypto.Kzg.BlobToPoly.RISCV64.Parser.projected y) := by
  have inp := congrArg Region.base ((h.scalar_input which).trans (g.scalar_input which).symm)
  have out := congrArg Region.base ((h.scalar_output which).trans (g.scalar_output which).symm)
  refine ⟨?_,inp,out,h.link.trans g.link.symm,?_⟩
  · change s.reg 2#5 = t.reg 2#5
    rw [h.sp,g.sp]
    simp only [stack,Stack.child,Stack.body,same.sp]
  · change digestAt (restrictMem _ s.mem) (s.reg 10#5) =
        digestAt (restrictMem _ t.mem) (t.reg 10#5)
    rw [Crypto.Kzg.BlobToPoly.RISCV64.Parser.digest_view,Crypto.Kzg.BlobToPoly.RISCV64.Parser.digest_view]
    exact (h.scalar_bytes p which).trans (g.scalar_bytes q which).symm

#print axioms Launched.scalar_public

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
