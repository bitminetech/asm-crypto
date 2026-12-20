import Proofs.KzgVerifyBlobKzgProofBatch.ARMChallengeJourney

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

structure GateAccess (ctx : Context) (s : State) : Prop extends Records.Installed ctx s where
  align : s.spAligned = true
  read : s.mem.canRead (s.sp+32#64) 8 = true

structure CopyAccess (ctx : Context) (l : Caller.Layout) (v : Input) (s : State) : Prop where
  pool : Literal s.mem (literal ctx.base) (l.scratch v)
  reads : ReadBlock s.mem (literal ctx.base)
  writes : WriteBlock s.mem (cell (l.scratch v) v.blobs.size 0 false).base

theorem enter (d : Records.Current l v entry s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame entry))
    (pos : s.pc = ctx.base + 584#64) (live : s.status = .Running) (g : GateAccess ctx s) :
    Guard ctx v.blobs.size s :=
  ⟨g.profile,pos,d.count space valid,g.code,live,g.align,g.read⟩

theorem Guard.movement (h : Guard ctx v.blobs.size s) :
    Movement ctx l v entry s (branch s) := by
  rw [h.effect]
  exact ⟨by constructor <;> rfl,rfl,Caller.Progress.refl _ _ _ _ _ _ _⟩

theorem Guard.begin (h : Guard ctx v.blobs.size s) (d : Records.Current l v entry s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (pos : 0 < v.blobs.size) (g : CopyAccess ctx l v (branch s)) :
    Start ctx (l.scratch v) v.blobs.size (branch s) := by
  have loc := d.advance h.movement space held
  have pc := h.state.1
  rw [if_neg (Nat.ne_of_gt pos)] at pc
  refine ⟨h.profile,pc,?_,?_,?_,g.pool,g.reads,g.writes⟩
  · rw [h.effect];exact h.live
  · rw [h.state.2.2];exact h.image
  · rw [h.effect]
    exact d.tables.columns.powers

#print axioms enter
#print axioms Guard.movement
#print axioms Guard.begin
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
