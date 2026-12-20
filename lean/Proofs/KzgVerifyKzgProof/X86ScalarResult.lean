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


open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromBytes (parse)

theorem Launched.scalar_resume (p : Entry l v base fast auth a)
    (h : Launched l v base fast a s c) (q : c.scalar)
    {w : Crypto.Kzg.BlobToPoly.X86_64.Parser.Passing (target c fast base) s auth} {e}
    (run : Crypto.Kzg.VerifyKzgProof.X86_64.Scalar.Execution w e t) : Resumed l v base a t c := by
  have r := run.result
  have frame : Child (stack a) 136 (l.worker.slot c.slot) (memory s) (memory t) := by
    rw [← h.scalar_output q]
    refine ⟨by change 136 ≤ 3752;decide,Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_⟩
    intro x st out
    rw [← h.scalar_stack] at st
    change some (none,t.mem.read x) = some (none,s.mem.read x)
    rw [run.frame x (fun hit => hit.elim st out)]
  have abi : Restored s t := by
    exact ⟨r.pc,r.stack,r.live,r.saved⟩
  refine h.resume p abi frame (Phase.scalar_result q ?_)
  rw [← h.scalar_bytes p q]
  refine ⟨r.status,?_⟩
  intro value parsed
  have dest := h.scalar_output q
  rw [VerifyImpl.Layout.at_slot] at dest
  have addr := congrArg Region.base dest
  change (Crypto.Kzg.FrFromBytes.X86_64.outputRegion s).base = l.worker.ptr c.slot at addr
  rw [← addr]
  have bytes := r.value
  erw [parsed] at bytes
  exact bytes

#print axioms Launched.scalar_resume

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
