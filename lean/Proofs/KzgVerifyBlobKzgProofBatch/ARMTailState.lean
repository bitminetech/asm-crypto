import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightingPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail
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

structure Current (l : Caller.Layout) (v : Input) (caller s : State) : Prop where
  stack : s.sp = (frame caller).body
  cfg : s.readReg64 .x19 = l.settings
  scratch : s.readReg64 .x23 = l.work + 8#64
  out : s.readReg64 .x24 = l.valid
  count : s.readReg64 .x25 = BitVec.ofNat 64 v.blobs.size
  cg : s.mem.read64 (s.sp + 0#64) = l.work + 532488#64
  ptr : s.readReg64 .x28 = l.work + 524328#64
  columns : Columns l v s

structure Position (ctx : Context) (l : Caller.Layout) (v : Input) (caller : State)
    (i : Nat) (s : State) : Prop extends Current l v caller s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (armSite .differences).offset
  index : (s.readReg64 .x26).toNat = i
  live : s.status = .Running

structure Step (ctx : Context) (l : Caller.Layout) (v : Input) (caller s t : State) : Prop
    extends Movement ctx l v caller s t where
  ptr : t.readReg64 .x28 = s.readReg64 .x28

theorem Step.trans (h : Step ctx l v caller s t) (k : Step ctx l v caller t u) :
    Step ctx l v caller s u :=
  ⟨h.toMovement.trans k.toMovement,k.ptr.trans h.ptr⟩

theorem Current.keep (d : Current l v caller s) (regs : Fixed s t)
    (stack : t.sp = s.sp) (ptr : t.readReg64 .x28 = s.readReg64 .x28)
    (words : ∀ off : Nat, off + 8 ≤ 72 →
      t.mem.read64 (t.sp + BitVec.ofNat 64 off) =
        s.mem.read64 (s.sp + BitVec.ofNat 64 off)) :
    Current l v caller t :=
  ⟨stack.trans d.stack,regs.cfg.trans d.cfg,regs.scratch.trans d.scratch,regs.out.trans d.out,
    regs.count.trans d.count,(words 0 (by decide)).trans d.cg,ptr.trans d.ptr,
    ⟨(words 16 (by decide)).trans d.columns.zs,
    (words 24 (by decide)).trans d.columns.ys,
    (words 32 (by decide)).trans d.columns.powers,
    (words 40 (by decide)).trans d.columns.products,
    (words 48 (by decide)).trans d.columns.differences,
    (words 56 (by decide)).trans d.columns.message,
    (words 64 (by decide)).trans d.columns.msm⟩⟩

theorem Current.advance (d : Current l v caller s) (m : Step ctx l v caller s t)
    (space : Caller.Space l v (frame caller)) :
    Current l v caller t := by
  apply d.keep m.fixed m.stable m.ptr
  intro off fits
  rw [m.stable,d.stack]
  exact m.progress.word (Initialize.split space.room) (by decide) fits

theorem Current.size (d : Current l v caller s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) :
    (s.readReg64 .x25).toNat = v.blobs.size := by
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail
