import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightingPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

structure Current (l : Caller.Layout) (v : Input) (caller s : CPU) : Prop where
  stack : s.reg 2 = (frame caller).body
  cfg : s.reg 9 = l.settings
  scratch : s.reg 21 = l.work + 8#64
  out : s.reg 22 = l.valid
  count : s.reg 23 = BitVec.ofNat 64 v.blobs.size
  cg : s.reg 25 = l.work + 532488#64
  ptr : s.reg 18 = l.work + 524328#64
  columns : Columns l v s

structure Position (ctx : Context) (l : Caller.Layout) (v : Input) (caller : CPU)
    (i : Nat) (s : CPU) : Prop extends Current l v caller s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (rvSite .differences).offset
  index : (s.reg 24).toNat = i

structure Step (ctx : Context) (l : Caller.Layout) (v : Input) (caller s t : CPU) : Prop
    extends Movement ctx l v caller s t

theorem Step.trans (h : Step ctx l v caller s t) (k : Step ctx l v caller t u) :
    Step ctx l v caller s u :=
  ⟨h.toMovement.trans k.toMovement⟩

theorem Current.keep (d : Current l v caller s) (regs : Fixed s t)
    (stack : t.reg 2 = s.reg 2)
    (words : ∀ off : Nat, off + 8 ≤ 40 →
      t.mem.read64 (t.reg 2 + BitVec.ofNat 64 off) =
        s.mem.read64 (s.reg 2 + BitVec.ofNat 64 off)) :
    Current l v caller t :=
  ⟨stack.trans d.stack,regs.cfg.trans d.cfg,regs.scratch.trans d.scratch,regs.out.trans d.out,
    regs.count.trans d.count,regs.cg.trans d.cg,regs.blobs.trans d.ptr,
    ⟨regs.zs.trans d.columns.zs,
    regs.ys.trans d.columns.ys,
    (words 0 (by decide)).trans d.columns.powers,
    (words 8 (by decide)).trans d.columns.products,
    (words 16 (by decide)).trans d.columns.differences,
    (words 24 (by decide)).trans d.columns.message,
    (words 32 (by decide)).trans d.columns.msm⟩⟩

theorem Current.advance (d : Current l v caller s) (m : Step ctx l v caller s t)
    (space : Caller.Space l v (frame caller)) :
    Current l v caller t := by
  apply d.keep m.fixed m.stable
  intro off fits
  rw [m.stable,d.stack]
  exact m.progress.word (Initialize.split space.room) (by decide) fits

theorem Current.size (d : Current l v caller s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) :
    (s.reg 23).toNat = v.blobs.size := by
  have h := valid.ready.enough
  change 2097152 + 8192 * v.blobs.size ≤ v.capacity at h
  have := space.valid.capacity
  rw [d.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Current.layout (d : Current l v caller s) :
    LinearArgs.Layout .differences (l.scratch v) v.blobs.size s := by
  refine ⟨d.count,d.scratch,d.columns.differences,d.columns.powers,?_⟩
  have eq : 532568 + 720 * v.blobs.size = Crypto.Kzg.BatchImages.Workspace.blobMsm v.blobs.size := by
    unfold Crypto.Kzg.BatchImages.Workspace.blobMsm Crypto.Kzg.BatchImages.Workspace.blobData
    omega
  have loc := d.columns.msm
  rw [eq] at loc
  exact loc

#print axioms Step.trans
#print axioms Current.keep
#print axioms Current.advance
#print axioms Current.size
#print axioms Current.layout
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail
