import Proofs.KzgVerifyBlobKzgProofBatch.X86RecordFinish
import Proofs.KzgVerifyBlobKzgProofBatch.CallerWindow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : Cpu}
open Crypto.X86_64 (DataByte)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
variable {a : Batch} {log : NativeHash.Log} {body : Reduction.Log}

structure RandomAccess (ctx : Context) (reduce : Bool) (s : Cpu) : Prop extends Installed ctx s where
  ready : Ready ctx.auth s (RandomArgs.ops reduce)
  can : canonical (Dispatch.target ctx.profile (RandomArgs.call reduce ctx.adx) ctx.base) = true
  push : PermittedAccesses ctx.auth (execute (RandomArgs.ops reduce) s)
    (Calls.call ctx.profile (RandomArgs.call reduce ctx.adx)) (Calls.callPush s)

structure HashAccess (ctx : Context) (a : Batch) (s : Cpu) : Prop where
  args : RandomAccess ctx false s
  resources : NativeHash.Resources (HashStage.target ctx) (Transcript.request a)
    ctx.auth (HashStage.fast ctx) (HashStage.entry ctx s)

theorem Written.start (d : Written ctx l v entry s) (g : RandomAccess ctx false s)
    (space : Caller.Space l v (frame entry)) :
    RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base ctx.adx ctx.auth s := by
  refine ⟨fun _ => d.buffer,d.cursor,by simp,g.profile,d.pc,g.code,g.entry,d.live,g.ready,g.can,g.push,?_,?_⟩
  · rw [PointArgs.sp,d.stack];exact space.link
  · rw [PointArgs.sp,d.stack];exact space.linkScratch

theorem hashStack (d : Current l v entry s) (h : RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base ctx.adx ctx.auth s) :
    (HashStage.entry ctx s).regs.get .rsp = (frame entry).child := by
  have eq := h.enter.2.2.2.2.2.1
  unfold PointArgs.sp at eq
  rw [HashStage.entry,eq,d.stack]
  rfl

theorem reduceStack (d : Current l v entry s) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base ctx.adx ctx.auth s) :
    (Reduction.entry ctx s).regs.get .rsp = (frame entry).child := by
  have eq := h.enter.2.2.2.2.2.1
  unfold PointArgs.sp at eq
  rw [Reduction.entry,eq,d.stack]
  rfl

theorem hashAway (d : Current l v entry s) (h : RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base ctx.adx ctx.auth s)
    (space : Caller.Space l v (frame entry)) :
    (NativeHash.stackArea (HashStage.fast ctx) (HashStage.entry ctx s)).Disjoint (l.scratch v) := by
  have stack := hashStack d h
  unfold NativeHash.stackArea
  split
  · rw [stack]
    exact space.scratchChild (d := 136) (by change 136 ≤ 3688;decide)
  · change (⟨(HashStage.entry ctx s).regs.get .rsp - 504#64,512⟩ : Region).Disjoint _
    rw [stack]
    exact space.window (d := 504) (len := 512) (by change 504 ≤ 3688;decide)
      (by change 512 ≤ 504 + 8;decide)

theorem reduceAway (d : Current l v entry s) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base ctx.adx ctx.auth s)
    (space : Caller.Space l v (frame entry)) :
    (Crypto.Kzg.FrFromDigest.X86_64.ownedStack (Reduction.entry ctx s)).Disjoint (l.scratch v) := by
  change (⟨(Reduction.entry ctx s).regs.get .rsp - 136#64,136⟩ : Region).Disjoint _
  rw [reduceStack d h]
  exact space.scratchChild (d := 136) (by change 136 ≤ 3688;decide)

def Written.site (d : Written ctx l v entry s) (g : HashAccess ctx a s)
    (space : Caller.Space l v (frame entry)) : HashStage.Site ctx (l.scratch v) v.blobs.size a s :=
  let front := d.start g.args space
  ⟨front,ctx.auth,rfl,g.resources,hashAway d.toCurrent front space⟩

#print axioms Written.start
#print axioms hashStack
#print axioms reduceStack
#print axioms hashAway
#print axioms reduceAway
#print axioms Written.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
