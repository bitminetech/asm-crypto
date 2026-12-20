import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightingPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail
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

structure Current (l : Caller.Layout) (v : Input) (caller s : Cpu) : Prop where
  stack : s.regs.get .rsp = (frame caller).body
  cfg : s.regs.get .rbx = l.settings
  scratch : s.regs.get .r14 = l.work + 8#64
  out : s.regs.get .r15 = l.valid
  count : s.regs.get .r13 = BitVec.ofNat 64 v.blobs.size
  cg : s.mem.readSize .q (s.regs.get .rsp + 0#64) = l.work + 532488#64
  columns : Columns l v s

structure Position (ctx : Context) (l : Caller.Layout) (v : Input) (caller : Cpu)
    (i : Nat) (s : Cpu) : Prop extends Current l v caller s where
  pc : s.rip = ctx.base + BitVec.ofNat 64 (x86Site .differences).offset
  index : (Loops.index s).toNat = i
  live : s.ms = none

structure Step (ctx : Context) (l : Caller.Layout) (v : Input) (caller s t : Cpu) : Prop
    extends Movement ctx l v caller s t

theorem Step.trans (h : Step ctx l v caller s t) (k : Step ctx l v caller t u) :
    Step ctx l v caller s u :=
  ⟨h.toMovement.trans k.toMovement⟩

theorem Current.keep (d : Current l v caller s) (regs : Fixed s t)
    (stack : t.regs.get .rsp = s.regs.get .rsp)
    (words : ∀ off : Nat, off + 8 ≤ 80 →
      t.mem.readSize .q (t.regs.get .rsp + BitVec.ofNat 64 off) =
        s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off)) :
    Current l v caller t :=
  ⟨stack.trans d.stack,regs.cfg.trans d.cfg,regs.scratch.trans d.scratch,regs.out.trans d.out,
    regs.count.trans d.count,(words 0 (by decide)).trans d.cg,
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
  apply d.keep m.fixed m.stable
  intro off fits
  rw [m.stable,d.stack,byteView_read64,byteView_read64]
  exact m.progress.word (Initialize.split space.room) (by decide) fits

theorem Current.size (d : Current l v caller s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) :
    (s.regs.get .r13).toNat = v.blobs.size := by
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail
