import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceFrame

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

structure GuardAccess (ctx : Context) (s : Cpu) : Prop extends Records.Installed ctx s where
  counter : Loops.Counter ctx.auth s
  target : canonical (s.rip + (x86Site .differences).exitDelta) = true

structure ExitAccess (ctx : Context) (s : Cpu) : Prop extends Records.Installed ctx s where
  counter : Loops.Counter ctx.auth s
  target : canonical (s.rip + (x86Site .differences).backDelta) = true

theorem guard (d : Tail.Position ctx l v caller i s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) (g : GuardAccess ctx s) :
    Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s :=
  ⟨g.profile,d.pc,d.index,d.toCurrent.size space valid,g.code,g.entry,g.counter,d.live,g.target⟩

theorem counterSlot (d : Tail.Current l v caller s)
    (space : Caller.Space l v (frame caller)) (j : Nat) (fits : j + 8 ≤ 104) :
    (⟨s.regs.get .rsp + BitVec.ofNat 64 j,8⟩ : Region).Valid ∧
    (⟨s.regs.get .rsp + BitVec.ofNat 64 j,8⟩ : Region).Disjoint (l.scratch v) := by
  have b := Initialize.split space.room
  rw [d.stack]
  have sub := Crypto.HMACSHA256.regionSlice_inside _ j 8 b.localValid fits
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ j 8 b.localValid fits,
    fun q hit => space.scratch q ⟨b.localIn q (sub q hit.1),hit.2⟩⟩

theorem returning (d : Tail.Position ctx l v caller i s)
    (test : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (before : Progress v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i) (run : Body ctx v (l.scratch v) i (tested s) tr u)
    (g : ExitAccess ctx u) : Exit ctx (l.scratch v) v.blobs.size i u := by
  have h : Passed ctx l v caller s (tested s) := Delta.testFrame test
  obtain ⟨row,cur⟩ := (guarded test before).current lt
  obtain ⟨k,pos,live⟩ := run.passed (d.toCurrent.advance h.toStep space) valid space held cur
  have step := h.trans k
  have last := d.toCurrent.advance step.toStep space
  have count := last.size space valid
  have index := (congrArg BitVec.toNat step.index).trans d.index
  have slot := counterSlot last space 80 (by decide)
  exact ⟨⟨g.profile,pos,index,count,g.code,g.entry,g.counter,live,g.target⟩,slot.1,slot.2⟩

def BodyAccess.begin (g : BodyAccess ctx l v i (tested s))
    (d : Tail.Position ctx l v caller i s) (test : Loops.Guard .differences ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (before : Differences.Current v (l.scratch v) (Crypto.X86_64.byteView (tested s).mem) a i row) :
    Setup ctx v (l.scratch v) i (tested s) := by
  have h : Passed ctx l v caller s (tested s) := Delta.testFrame test
  have idx : Loops.index s = BitVec.ofNat 64 i := by rw [← d.index];simp
  exact g.setup (d.toCurrent.advance h.toStep space) valid space held before (h.index.trans idx)
    (g.prep.begin d test valid space held lt before)

#print axioms guard
#print axioms counterSlot
#print axioms returning
#print axioms BodyAccess.begin
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
