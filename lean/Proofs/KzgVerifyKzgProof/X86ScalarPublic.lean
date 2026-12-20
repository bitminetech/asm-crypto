import Proofs.KzgVerifyKzgProof.X86ScalarSite
import Proofs.KzgVerifyKzgProof.X86Back
import Proofs.KzgVerifyKzgProof.X86ScalarRun

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


open Crypto.Kzg.FrFromDigest (digestAt)

theorem Launched.scalar_public (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.scalar) (same : Same a b)
    (w : Crypto.Kzg.BlobToPoly.X86_64.Parser.Passing (target c fast base) s auth)
    (y : Crypto.Kzg.BlobToPoly.X86_64.Parser.Passing (target c fast base) t right) :
    Crypto.Kzg.FrFromBytes.X86_64.SamePublic (Crypto.Kzg.BlobToPoly.X86_64.Parser.projected w) (Crypto.Kzg.BlobToPoly.X86_64.Parser.projected y) := by
  have inp := congrArg Region.base ((h.scalar_input which).trans (g.scalar_input which).symm)
  have out := congrArg Region.base ((h.scalar_output which).trans (g.scalar_output which).symm)
  refine ⟨?_,inp,out,h.link.trans g.link.symm,?_⟩
  · change s.regs.get .rsp = t.regs.get .rsp
    rw [h.sp,g.sp]
    simp only [stack,Stack.child,Stack.body,same.sp]
  · exact (h.scalar_bytes p which).trans (g.scalar_bytes q which).symm

#print axioms Launched.scalar_public

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
