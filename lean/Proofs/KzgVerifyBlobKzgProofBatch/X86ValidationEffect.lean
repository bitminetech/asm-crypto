import Proofs.KzgVerifyBlobKzgProofBatch.X86RowEffect
import Proofs.KzgVerifyBlobKzgProofBatch.CallerUnpublished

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

open Initialize (frame)
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu}

theorem jumpEffect (jump : Back .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (space : Caller.Space l v (frame entry))
    (sp : s.regs.get .rsp = ctx.stack + 8#64) (pointer : ctx.stack = (frame entry).child)
    (valid : (⟨Loops.addr s,8⟩ : Region).Valid) :
    Caller.Unpublished l v (frame entry) 48 (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (backState s).mem) := by
  have addr : Loops.addr s = (frame entry).body + 80#64 := by
    rw [Loops.addr,sp,pointer]
    change (frame entry).body - 8#64 + 8#64 + 80#64 = _
    rw [BitVec.sub_add_cancel]
  have bounds := Initialize.split space.room
  have sub : Crypto.BlsMillerLoop.Within (⟨Loops.addr s,8⟩ : Region) (Caller.locals (frame entry) 104) := by
    rw [addr]
    exact Crypto.HMACSHA256.regionSlice_inside _ 80 8 bounds.localValid (by decide : 80+8 ≤ 104)
  apply space.localWrite bounds sub
  intro q miss
  rw [backState,Loops.advance _ _ jump.live jump.canonicalPC,Loops.increased _ jump.live]
  change (Crypto.X86_64.byteView (s.mem.writeSize .q (Loops.addr s) (Loops.index s + 1))).cells q = _
  rw [Crypto.X86_64.byteView_write64]
  exact BlsPairingCheck.outside_store _ _ valid q miss

theorem Run.effect (h : Run ctx v (l.buffers v) i s trace t k)
    (space : Caller.Space l v (frame entry)) (pointer : ctx.stack = (frame entry).child)
    (stack : s.regs.get .rsp = ctx.stack + 8#64) (pre : Rows v (l.scratch v) (Crypto.X86_64.byteView s.mem) i a) :
    Caller.Unpublished l v (frame entry) 48 (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) := by
  induction h generalizing a with
  | stop done guard =>
    rw [testState,guard.state.2.2.1]
    exact Caller.Unpublished.refl _ _ _ _ _
  | @fail i s trace u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure ctx.adx exit.profile ctx.base ctx.auth u exit.pc exit.image exit.entry exit.live raw exit.grants exit.target exit.ret
    rw [run.2.2.2.2.2.2.1]
    exact (turn.effect space stack pointer).unpublished space (Initialize.split space.room)
  | @more i s row u tail t k turn ok gate jump valid free rest ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump valid free
    have start := (turn.effect space stack pointer).unpublished space (Initialize.split space.room)
    have mid : (next .proof ctx.base u).regs.get .rsp = ctx.stack + 8#64 :=
      (gateStack _ _ _).trans (turn.stack stack)
    have back := jumpEffect (entry := entry) (l := l) (ctx := ctx) (v := v) jump space mid pointer valid
    rw [(gate.run ok).2.2] at back
    exact (start.trans back).trans (ih ((jump.state turn.lt).2.1.trans mid) after)

#print axioms jumpEffect
#print axioms Run.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
