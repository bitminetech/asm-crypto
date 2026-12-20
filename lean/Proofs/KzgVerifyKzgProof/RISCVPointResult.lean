import Proofs.KzgVerifyKzgProof.RISCVPoint
import Proofs.KzgVerifyKzgProof.RISCVBack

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
open Crypto.HMACSHA256 (stackRegion)

theorem Launched.point_resume (p : Entry l v base a)
    (h : Launched l v base a s c) (q : c.point)
    (r : KzgValidateG1.RISCV64.Result (base + BitVec.ofInt 64 (delta c)) s t)
    (ac : Retained s.mem t.mem)
    (outside : ∀ x, ¬(KzgValidateG1.RISCV64.scopeAt (base + BitVec.ofInt 64 (delta c)) s).exclusive x → t.mem.cells x = s.mem.cells x) :
    Resumed l v base a t c := by
  have frame : Child (stack a) 2880 (l.worker.slot c.slot) (memory s) (memory t) := by
    rw [← h.point_output q]
    refine ⟨by change 2880 ≤ 4064;decide,ac,?_⟩
    intro x st out
    rw [← h.point_stack] at st
    exact outside x (fun hit => hit.elim st out)
  have abi : Restored s t := by
    exact ⟨r.pc,r.stack,r.saved,r.gp,r.tp⟩
  refine h.resume p abi frame (Phase.point_result q ?_)
  rw [← h.point_bytes p q]
  refine ⟨r.status,?_⟩
  have dest := h.point_output q
  rw [VerifyImpl.Layout.at_slot] at dest
  have addr := congrArg Region.base dest
  change s.reg 11#5 = l.worker.ptr c.slot at addr
  rw [← addr]
  exact r.point

theorem Launched.point_public (p : Entry l v base a) (q : Entry l v base b)
    (h : Launched l v base a s c) (g : Launched l v base b t c)
    (which : c.point) (same : Same a b) : BlsG1Uncompress.RISCV64.SamePublic s t := by
  have inp := congrArg Region.base ((h.point_input which).trans (g.point_input which).symm)
  have out := congrArg Region.base ((h.point_output which).trans (g.point_output which).symm)
  refine ⟨?_,inp,out,h.link.trans g.link.symm,(h.point_bytes p which).trans (g.point_bytes q which).symm⟩
  rw [h.sp,g.sp]
  simp only [stack,Stack.child,Stack.body,same.sp]

#print axioms Launched.point_resume
#print axioms Launched.point_public

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
