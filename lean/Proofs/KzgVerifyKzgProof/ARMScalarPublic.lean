import Proofs.KzgVerifyKzgProof.ARMScalarSite
import Proofs.KzgVerifyKzgProof.ARMBack

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

theorem Launched.scalar_public (p : Entry l v base a) (q : Entry l v base b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.scalar) (same : Same a b)
    (w : Crypto.Kzg.BlobToPoly.ARM64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s)
    (y : Crypto.Kzg.BlobToPoly.ARM64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) t) :
    Crypto.Kzg.FrFromBytes.ARM64.SamePublic (Crypto.Kzg.BlobToPoly.ARM64.Parser.projected w) (Crypto.Kzg.BlobToPoly.ARM64.Parser.projected y) := by
  have inp := congrArg Region.base ((h.scalar_input which).trans (g.scalar_input which).symm)
  have out := congrArg Region.base ((h.scalar_output which).trans (g.scalar_output which).symm)
  refine ⟨?_,inp,out,h.link.trans g.link.symm,?_⟩
  · change s.sp = t.sp
    rw [h.sp,g.sp]
    simp only [stack,Stack.child,Stack.body,same.sp]
  · change digestAt (restrictMem _ s.mem) (s.readReg64 .x0) =
        digestAt (restrictMem _ t.mem) (t.readReg64 .x0)
    rw [Crypto.Kzg.BlobToPoly.ARM64.Parser.digest_view,Crypto.Kzg.BlobToPoly.ARM64.Parser.digest_view]
    exact (h.scalar_bytes p which).trans (g.scalar_bytes q which).symm

#print axioms Launched.scalar_public

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
