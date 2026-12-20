import Proofs.KzgVerifyBlobKzgProofBatch.X86EvaluationEffect
import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerStack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Dispatch (target)
open Calculate (call launch)

variable {img : Challenge.X86_64.Image} {l : Layout} {proofs : Region} {p : Placement}
  {base k : Address} {b : Blob} {c proof : Bytes48} {adx : Bool} {auth : Authority} {s u : Cpu} {es : RowTrace} {which : Check}

open Initialize (frame)
variable {caller : Caller.Layout} {v : Input} {entry : Cpu}

theorem afterParse {first point args body} {decoded : Cpu}
    (start : Parse.AfterPoint l.row p base adx auth l.commitments s first point decoded)
    (parse : Parse.Stage l.row p base adx auth (next .commitment base decoded) args body u)
    (space : Caller.Space caller v (frame entry))
    (scratch : l.row.scratch = caller.scratch v)
    (key : (l.row.point l.commitments false).Valid)
    (stack : s.regs.get .rsp - 8#64 = (frame entry).child) :
    Caller.Effect caller v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  have commitment := start.point.effect space key scratch (by decide : 2568 ≤ 3688) stack rfl
  have ptr : (next .commitment base decoded).regs.get .rsp - 8#64 = (frame entry).child := by
    rw [gateStack,pointStack start.point]
    exact stack
  have parsed := parse.effect space scratch (by decide : 200 ≤ 3688) ptr rfl
  rw [(start.gate.run start.zero).2.2] at parsed
  exact commitment.trans parsed

theorem bodyEffect (h : Body img l proofs p base k b c proof adx auth s es u which)
    (space : Caller.Space caller v (frame entry))
    (scratch : l.row.scratch = caller.scratch v)
    (key : (l.row.point l.commitments false).Valid)
    (signature : (l.row.point proofs true).Valid)
    (stack : s.regs.get .rsp - 8#64 = (frame entry).child) (ptr : k = (frame entry).child) :
    Caller.Effect caller v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  cases h with
  | commitment run _ _ => exact run.effect space key scratch (by decide : 2568 ≤ 3688) stack rfl
  | parse start _ run _ _ => exact afterParse (l := l) start run space scratch key stack
  | proofPoint prep _ calculation run _ =>
    have first := afterParse (l := l) prep.before.commitment prep.before.parse space scratch key stack
    have middle := prep.effect calculation space scratch
      (by decide : 568 ≤ 3688) (by decide : 520 ≤ 3688) ptr rfl
    rw [(prep.before.gate.run prep.before.zero).2.2] at middle
    have last := run.effect space signature scratch (by decide : 2568 ≤ 3688)
      (prep.returnStack calculation ptr) rfl
    exact (first.trans middle).trans last

theorem Turn.effect {ctx : Context} {i : Nat}
    (h : Turn ctx v (caller.buffers v) i s es u which)
    (space : Caller.Space caller v (frame entry))
    (stack : s.regs.get .rsp = ctx.stack + 8#64) (pointer : ctx.stack = (frame entry).child) :
    Caller.Effect caller v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  have ptr : (testState s).regs.get .rsp - 8#64 = (frame entry).child := by
    unfold testState
    rw [h.guard.state.2.1,stack,BitVec.add_sub_cancel]
    exact pointer
  have body := bodyEffect h.body space rfl (h.valid.point h.lt false) (h.valid.point h.lt true) ptr pointer
  unfold testState at body
  rw [h.guard.state.2.2.1] at body
  exact body

#print axioms afterParse
#print axioms bodyEffect
#print axioms Turn.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
