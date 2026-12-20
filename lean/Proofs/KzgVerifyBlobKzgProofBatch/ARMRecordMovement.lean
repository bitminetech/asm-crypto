import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderRegisters

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

theorem fixedTables (d : Tables l v s) (regs : Fixed s t)
    (words : ∀ off : Nat, off + 8 ≤ 72 →
      t.mem.read64 (t.sp + BitVec.ofNat 64 off) =
        s.mem.read64 (s.sp + BitVec.ofNat 64 off)) :
    Tables l v t :=
  ⟨⟨regs.cfg.trans d.positions.cfg,
    regs.blobs.trans d.positions.blobs,
    regs.keys.trans d.positions.keys,
    regs.proofs.trans d.positions.proofs,
    regs.scratch.trans d.positions.scratch,
    regs.out.trans d.positions.out,
    regs.count.trans d.positions.count,
    (words 0 (by decide)).trans d.positions.cg,
    (words 8 (by decide)).trans d.positions.pg⟩,
    ⟨(words 16 (by decide)).trans d.columns.zs,
    (words 24 (by decide)).trans d.columns.ys,
    (words 32 (by decide)).trans d.columns.powers,
    (words 40 (by decide)).trans d.columns.products,
    (words 48 (by decide)).trans d.columns.differences,
    (words 56 (by decide)).trans d.columns.message,
    (words 64 (by decide)).trans d.columns.msm⟩⟩

structure Movement (ctx : Context) (l : Caller.Layout) (v : Input) (entry s t : State) : Prop where
  fixed : Fixed s t
  stable : t.sp = s.sp
  progress : Caller.Progress ctx.parent l v (frame entry) 72 96 s.mem t.mem

theorem Movement.trans (a : Movement ctx l v entry s t) (b : Movement ctx l v entry t u) :
    Movement ctx l v entry s u :=
  ⟨a.fixed.trans b.fixed,b.stable.trans a.stable,a.progress.trans b.progress⟩

theorem Movement.tables (h : Movement ctx l v entry s t) (d : Tables l v s)
    (space : Caller.Space l v (frame entry)) (stack : s.sp = (frame entry).body) : Tables l v t := by
  apply fixedTables d h.fixed
  intro off fits
  rw [h.stable,stack]
  exact h.progress.word (Initialize.split space.room) (by decide) fits

theorem Transfer.movement (h : Transfer ctx r s xs t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (work : r.scratch = l.scratch v) : Movement ctx l v entry s t :=
  ⟨h.fixed,h.result.2.1,((h.effect space work).scheduled ctx.parent).progress space held
    (Initialize.split space.room) (by change 72 ≤ 176; decide)⟩

theorem Leg.movement (h : Leg ctx b y s time xs es t)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (work : b.scratch = l.scratch v) (stack : s.sp = (frame entry).body) : Movement ctx l v entry s t := by
  have e := h.effect space held work (by change 256 ≤ 3856; decide)
    (by simp [stack,Crypto.BlsMillerLoop.Stack.child,frame])
  exact ⟨h.preserves.baseRegs,h.result.2.1,e.progress space held (Initialize.split space.room) (by change 72 ≤ 176; decide)⟩

theorem headerMovement (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (ready : Crypto.Kzg.BatchImages.Workspace.Ready (l.scratch v) v.capacity v.blobs.size) :
    Movement ctx l v entry s (Header.out s) := by
  obtain ⟨_,_,_,_,stackEq,_,ram⟩ := h.toEntry.result ready
  refine ⟨h.toEntry.fixed ready,stackEq,?_⟩
  rw [ram]
  have split := Initialize.split space.room
  have first : Caller.Progress ctx.parent l v (frame entry) 72 96 s.mem
      (Transcript.init s.mem (Transcript.work (l.scratch v) v.blobs.size).base
        (BitVec.ofNat 64 v.blobs.size)) :=
    ((space.initialize ready _).scheduled ctx.parent).progress space held split (by change 72 ≤ 176; decide)
  exact first

#print axioms fixedTables
#print axioms Movement.trans
#print axioms Movement.tables
#print axioms Transfer.movement
#print axioms Leg.movement
#print axioms headerMovement
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
