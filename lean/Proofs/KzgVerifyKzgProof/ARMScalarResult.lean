import Proofs.BlsHashToG2Point.ARMRetain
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


open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromBytes (parse)

theorem Launched.scalar_resume (p : Entry l v base a)
    (h : Launched l v base fast a s c) (q : c.scalar)
    {w : Crypto.Kzg.BlobToPoly.ARM64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s} {e}
    (run : Crypto.Kzg.BlobToPoly.ARM64.Parser.Execution w e t) : Resumed l v base fast a t c := by
  have r := run.effect
  have frame : Child (stack a) 128 (l.worker.slot c.slot) (memory s) (memory t) := by
    rw [← h.scalar_output q]
    refine ⟨by change 128 ≤ 3952;decide,Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained run.path,?_⟩
    intro x st out
    rw [← h.scalar_stack] at st
    exact r.frame x st out
  have abi : Restored s t := by
    refine ⟨r.returned,r.abi.stack,r.live,?_,r.abi.x18_to_x30 ⟨18,by decide⟩ (by decide),
      BlsXmd.ARM64.vector_registers r.abi.vectors,fun _ => r.abi.vectors,r.abi.fpsr,r.abi.threadPointer⟩
    have regs : ∀ u : Fin 12, ∃ k : Fin 31, 18 ≤ k.val ∧
        Crypto.HMACSHA256.ARM64.savedRegister u.val = .gpr (BitVec.ofNat 5 k.val) := by decide +kernel
    intro u
    obtain ⟨k,lo,same⟩ := regs u
    rw [same]
    exact r.abi.x18_to_x30 k lo
  refine h.resume p abi frame (Phase.scalar_result q ?_)
  rw [← h.scalar_bytes p q]
  refine ⟨r.status,?_⟩
  intro value parsed
  have dest := h.scalar_output q
  rw [VerifyImpl.Layout.at_slot] at dest
  have addr := congrArg Region.base dest
  change (Crypto.Kzg.FrFromBytes.ARM64.outputRegion s).base = l.worker.ptr c.slot at addr
  rw [← addr]
  have bytes := r.bytes
  erw [parsed] at bytes
  exact bytes

#print axioms Launched.scalar_resume

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
