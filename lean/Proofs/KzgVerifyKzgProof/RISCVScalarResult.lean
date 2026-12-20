import Proofs.BlsHashToG2Point.RISCVRetain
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


open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromBytes (parse)

open Crypto.BlsG2Uncompress.RISCV64 (Stable poly_stable)

theorem scalar_stable {e : List (List Access)}
    (r : Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.Path base s e t) : Stable s t := by
  induction r with
  | nil => exact .refl _
  | cons _ p _ ih => exact (poly_stable p).trans ih

theorem Launched.scalar_resume (p : Entry l v base a)
    (h : Launched l v base a s c) (q : c.scalar)
    {w : Crypto.Kzg.BlobToPoly.RISCV64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s} {e}
    (run : Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.Execution w e t) : Resumed l v base a t c := by
  have r := run.effect
  have frame : Child (stack a) 224 (l.worker.slot c.slot) (memory s) (memory t) := by
    rw [← h.scalar_output q]
    refine ⟨by change 224 ≤ 4064;decide,⟨(scalar_stable run.path).permissions,(scalar_stable run.path).keeps_read⟩,?_⟩
    intro x st out
    rw [← h.scalar_stack] at st
    exact r.frame x st out
  have abi : Restored s t := by
    refine ⟨r.returned,r.sp,?_,r.fixed 3#5 (by decide),r.fixed 4#5 (by decide)⟩
    have regs : ∀ slot ∈ frameSlots, ∃ u : Fin 13, slot.register = Crypto.Kzg.FrFromDigest.RISCV64.savedReg u := by decide +kernel
    intro slot inside
    obtain ⟨u,same⟩ := regs slot inside
    rw [same]
    exact r.saved u
  refine h.resume p abi frame (Phase.scalar_result q ?_)
  rw [← h.scalar_bytes p q]
  refine ⟨r.status,?_⟩
  intro value parsed
  have dest := h.scalar_output q
  rw [VerifyImpl.Layout.at_slot] at dest
  have addr := congrArg Region.base dest
  change (Crypto.Kzg.FrFromBytes.RISCV64.outputRegion s).base = l.worker.ptr c.slot at addr
  rw [← addr]
  have bytes := r.bytes
  erw [parsed] at bytes
  exact bytes

#print axioms scalar_stable
#print axioms Launched.scalar_resume

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
