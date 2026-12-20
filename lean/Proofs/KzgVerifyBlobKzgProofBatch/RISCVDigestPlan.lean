import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestGrant

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : CPU}
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)
variable {a : Batch} {log : NativeHash.Log} {body : Reduction.Log}

open Crypto.Kzg.FrFromDigest.RISCV64 (scope)

theorem hashMovement {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Movement ctx l v entry s t :=
  ⟨hashFixed done,done.stack,((hashEffect done d valid space).scheduled ctx.parent).progress space held
    (Initialize.split space.room) (by change 40 ≤ 160;decide)⟩

theorem reduceMovement {h : Reduction.Site ctx (l.scratch v) v.blobs.size s} (done : Reduction.Complete v a h xs body t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Movement ctx l v entry s t :=
  ⟨reducedFixed done,done.stack,((reduceEffect done d valid space).scheduled ctx.parent).progress space held
    (Initialize.split space.room) (by change 40 ≤ 160;decide)⟩

structure ReduceAccess (ctx : Context) (s : CPU) : Prop where
  args : RandomAccess ctx true s
  child : DigestAccess (Reduction.target ctx) (Crypto.BlsFp6Mul.RISCV64.view (scope (Reduction.target ctx) (Reduction.entry ctx s)) (Reduction.entry ctx s))

theorem reduceStart {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t)
    (d : Written ctx l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (g : RandomAccess ctx true t) :
    RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base t := by
  have after := d.toCurrent.advance (hashMovement done d.toCurrent valid space held) space held
  exact ⟨by simp,(hashCursor done).trans d.cursor,fun _ => after.tables.positions.scratch,
    g.profile,done.pc,g.code,g.entry,g.read⟩

structure RandomPlan (ctx : Context) (l : Caller.Layout) (v : Input)
    (a : Batch) (time : Nat) (s : CPU) where
  loop : AccessPlan ctx l v (time + 38) (Header.out s)
  hash : ∀ {head rows i}, Header.Complete ctx (l.buffers v) v a time s head rows i → HashAccess ctx a i
  reduce : ∀ {head rows i args sha j} {h : HashStage.Site ctx (l.scratch v) v.blobs.size a i},
    Header.Complete ctx (l.buffers v) v a time s head rows i →
    HashStage.Complete (v := v) h args sha j → ReduceAccess ctx j

noncomputable def RandomPlan.support (p : RandomPlan ctx l v a time s)
    (d : Current l v entry s) (start : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    RandomStage.Support ctx (l.buffers v) v a time s := by
  have valid := p.loop.valid
  refine ⟨p.loop.setup d start space held,fun ran =>
    (written d start space held valid ran).site (p.hash ran) space,?_⟩
  intro head rows i args sha j ran done
  have last := written d start space held valid ran
  have g := p.reduce ran done
  have ready := reduceStart done last valid space held g.args
  have after := last.toCurrent.advance (hashMovement done last.toCurrent valid space held) space held
  exact grant after valid space ready g.child

theorem randomMovement {challenge : RandomStage.Trace}
    (ran : RandomStage.Run ctx (l.buffers v) v a time s challenge t)
    (d : Current l v entry s) (start : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Movement ctx l v entry s t := by
  cases ran with
  | done w hash reduced =>
    have m := headerFrame d start space held valid w
    have first := d.advance m space held
    have k := hashMovement hash first valid space held
    have last := reduceMovement reduced (first.advance k space held) valid space held
    exact (m.trans k).trans last

#print axioms hashMovement
#print axioms reduceMovement
#print axioms reduceStart
#print axioms RandomPlan.support
#print axioms randomMovement
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
