import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketGrants

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

open Crypto.BlsG2Neg (pointRegion)
open Crypto.BlsG2Neg.ARM64 (outputAddress)

theorem Run.returned (run : Run ctx v (l.scratch v) l.settings s e t)
    (stack : s.sp = (frame caller).child)
    (space : Caller.Space l v (frame caller)) :
    Tail.Held s t ∧ t.sp = s.sp ∧
    Caller.Effect l v (frame caller) s.mem t.mem ∧ t.pc = link ctx ∧ t.status = .Running := by
  cases run with
  | mk h ready settings serial fr actual =>
    have kept : Tail.Held s t := PointFront.savedHeld
      ⟨fr.result.saved 2,fr.result.saved 3,fr.result.saved 4,fr.result.saved 5,fr.result.saved 6,fr.result.saved 7,fr.result.saved 8,fr.result.saved 9,fr.result.saved 11⟩
    refine ⟨kept,fr.result.stack,?_,fr.result.returns.trans h.ret,fr.result.live⟩
    have ok := ready.usable 525080 288 (by decide) (by have := ready.space;omega)
    apply space.slot (depth := 96) (by change 96 ≤ 3856;decide) ok
    intro q below _ miss
    apply fr.outside q
    · change ¬(pointRegion (outputAddress s)).Contains q
      rw [h.dst]
      exact miss
    · change ¬(⟨s.sp - 96#64,96⟩ : Region).Contains q
      rw [stack]
      exact below

theorem Enter.frameState {tr : Trace} (run : Enter ctx v (l.scratch v) l.settings l.valid s tr t)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) s.mem t.mem ∧
    t.pc = link ctx ∧ t.status = .Running := by
  cases run with
  | mk h path =>
    obtain ⟨regs,stack,eff,last⟩ := path.returned (h.flipStack d) space
    refine ⟨d.keep (h.registers.trans regs) ?_,(h.effect).trans eff,last⟩
    exact stack.trans h.stack

#print axioms Run.returned
#print axioms Enter.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip
