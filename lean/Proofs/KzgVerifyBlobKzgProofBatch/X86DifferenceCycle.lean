import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceExit

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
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

open Tail (Passed Step)
open Differences (Progress)
variable {row : Values} {m : Cpu} {tr : BodyTrace} {trace : Trace}

theorem cursorMovement (h : Exit ctx (l.scratch v) v.blobs.size i s)
    (space : Caller.Space l v (frame caller)) (stack : s.regs.get .rsp = (frame caller).body) :
    Movement ctx l v caller s (next s) := by
  rw [next,Loops.advance _ _ h.jump.live h.jump.canonicalPC,Loops.increased _ h.jump.live]
  refine ⟨by constructor <;> rfl,rfl,?_⟩
  change Caller.Progress _ _ _ _ _ _ _ (byteView (s.mem.writeSize .q (s.regs.get .rsp + 80#64)
    (s.mem.readSize .q (s.regs.get .rsp + 80#64) + 1)))
  rw [byteView_write64,stack]
  exact space.store (Initialize.split space.room) (off := 80) (by decide) (by decide) _

theorem Turn.movement (turn : Turn ctx v (l.scratch v) i s tr u)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (before : Progress v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i) :
    Step ctx l v caller s (next u) := by
  have h : Passed ctx l v caller s (tested s) := Delta.testFrame turn.guard
  obtain ⟨row,cur⟩ := (guarded turn.guard before).current turn.lt
  have k := (turn.run.passed (d.advance h.toStep space) valid space held cur).1
  have m := (h.trans k).toStep
  apply m.trans
  exact ⟨cursorMovement turn.exit space (m.stable.trans d.stack)⟩

theorem Turn.position (turn : Turn ctx v (l.scratch v) i s tr u)
    (d : Tail.Position ctx l v caller i s) (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (before : Progress v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i) :
    Tail.Position ctx l v caller (i+1) (next u) := by
  have m := turn.movement d.toCurrent space held valid before
  have back := turn.exit.jump.state turn.lt
  refine ⟨d.toCurrent.advance m space,back.1,back.2.2.2,?_⟩
  rw [next,Loops.advance _ _ turn.exit.jump.live turn.exit.jump.canonicalPC,Loops.increased _ turn.exit.jump.live]
  exact turn.exit.jump.live

theorem Reached.state (past : Reached ctx v (l.scratch v) t i s)
    (first : Tail.Position ctx l v caller 0 t)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (initial : Weights.Weighted v (l.scratch v) (Crypto.X86_64.byteView t.mem) a) :
    Tail.Position ctx l v caller i s ∧ Progress v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i := by
  induction past with
  | first => exact ⟨first,Progress.start initial⟩
  | step _ turn ih =>
    exact ⟨turn.position ih.1 space held valid ih.2,(turn.step valid.ready ih.2).1⟩

theorem Run.movement (run : Run ctx v (l.scratch v) i s trace f)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (before : Progress v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i) :
    Step ctx l v caller s f := by
  induction run with
  | stop _ test =>
    have h : Passed ctx l v caller _ _ := Delta.testFrame test
    exact h.toStep
  | more turn _ ih =>
    have m := turn.movement d space held valid before
    exact m.trans (ih (d.advance m space) (turn.step valid.ready before).1)

theorem Run.live (h : Run ctx v (l.scratch v) i s trace f) :
    f.ms = none := by
  induction h with
  | stop _ guard =>
    rw [tested,Loops.branch _ _ guard.live guard.canonicalPC]
    exact guard.live
  | more _ _ ih => exact ih

#print axioms Run.live
#print axioms cursorMovement
#print axioms Turn.movement
#print axioms Turn.position
#print axioms Reached.state
#print axioms Run.movement
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
