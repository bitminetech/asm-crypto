import Proofs.KzgVerifyBlobKzgProofBatch.X86ChallengeJourney

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}

structure GateAccess (ctx : Context) (s : Cpu) : Prop extends Records.Installed ctx s where
  target : canonical (s.rip + 105#64) = true
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s gate

structure CopyAccess (ctx : Context) (l : Caller.Layout) (v : Input) (s : Cpu) : Prop where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s ops
  pool : Literal (byteView s.mem) (literal ctx.base) (l.scratch v)

theorem enter (d : Records.Current l v entry s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame entry))
    (pos : s.rip = ctx.base + 704#64) (live : s.ms = none) (g : GateAccess ctx s) :
    Guard ctx v.blobs.size s :=
  ⟨g.profile,pos,d.count space valid,g.code,g.entry,live,g.target,g.ready⟩

theorem Guard.movement (h : Guard ctx v.blobs.size s) :
    Movement ctx l v entry s (branch s) := by
  refine ⟨?_,h.state.2.1,?_⟩
  · constructor <;> rw [h.effect.2.1]
  · rw [h.state.2.2]
    exact Caller.Progress.refl _ _ _ _ _ _ _

theorem Guard.begin (h : Guard ctx v.blobs.size s) (d : Records.Current l v entry s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (pos : 0 < v.blobs.size) (g : CopyAccess ctx l v (branch s)) :
    Start ctx (l.scratch v) v.blobs.size (branch s) := by
  have loc := d.advance h.movement space held
  have pc := h.state.1
  rw [if_neg (Nat.ne_of_gt pos)] at pc
  have slot := loc.slot space 80 (by decide)
  refine ⟨h.profile,pc,h.effect.2.2.2,h.run.keeps_code h.entry h.image,h.entry,g.ready,
    ?_,g.pool,slot.1,slot.2⟩
  exact loc.tables.columns.powers

#print axioms enter
#print axioms Guard.movement
#print axioms Guard.begin
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
