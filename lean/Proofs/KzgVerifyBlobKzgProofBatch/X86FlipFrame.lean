import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketGrants

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

open Crypto.BlsG2Neg (pointRegion)
open Crypto.BlsG2Neg.X86_64 (destination)

theorem Run.returned (run : Run ctx v (l.scratch v) l.settings s e t)
    (stack : s.regs.get .rsp = (frame caller).child)
    (space : Caller.Space l v (frame caller)) :
    Tail.Held s t ∧ t.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) ∧ t.rip = link ctx ∧ t.ms = none := by
  cases run with
  | mk h ready settings serial fr actual =>
    have kept : Tail.Held s t := PointFront.savedHeld
      ⟨fr.result.saved 0,fr.result.saved 1,fr.result.saved 2,fr.result.saved 4,fr.result.saved 5,fr.result.saved 3⟩
    refine ⟨kept,fr.result.stack,?_,fr.result.returns.trans h.ret,fr.result.live⟩
    have ok := ready.usable 525080 288 (by decide) (by have := ready.space;omega)
    apply space.slot (depth := 128) (by change 128 ≤ 3688;decide) ok
    intro q below _ miss
    apply fr.outside q
    · change ¬(pointRegion (destination s)).Contains q
      rw [h.dst]
      exact miss
    · change ¬(⟨s.regs.get .rsp - 128#64,128⟩ : Region).Contains q
      rw [stack]
      exact below

theorem Enter.frameState {tr : Trace} (run : Enter ctx v (l.scratch v) l.settings l.valid s tr t)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller t ∧ Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) ∧
    t.rip = link ctx ∧ t.ms = none := by
  cases run with
  | mk h path =>
    obtain ⟨regs,stack,eff,last⟩ := path.returned (h.flipStack d) space
    refine ⟨d.keep (h.registers.trans regs) ?_,(h.effect d space).trans eff,last⟩
    have eq : h.cpu.regs.get .rsp = s.regs.get .rsp - 8#64 := h.stack
    rw [stack,eq]
    bv_omega

#print axioms Run.returned
#print axioms Enter.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
