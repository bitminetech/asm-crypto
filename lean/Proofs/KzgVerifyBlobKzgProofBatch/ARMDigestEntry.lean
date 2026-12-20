import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordFinish
import Proofs.KzgVerifyBlobKzgProofBatch.CallerWindow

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
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : State}
open Crypto.ARM64.Imported (BorrowEnvironment)
variable {a : Batch} {log : NativeHash.Log} {body : Reduction.Log}

structure RandomAccess (ctx : Context) (reduce : Bool) (s : State) : Prop extends Installed ctx s

structure HashAccess (ctx : Context) (a : Batch) (s : State) where
  args : RandomAccess ctx false s
  auth : Authority
  resources : NativeHash.Resources (HashStage.target ctx) (Transcript.request a)
    auth (HashStage.fast ctx) (HashStage.entry ctx s)

theorem Written.start (d : Written ctx l v entry s) (g : RandomAccess ctx false s) :
    RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base s := by
  exact ⟨fun _ => d.buffer,d.cursor,by simp,g.profile,d.pc,g.code,d.live⟩

theorem hashStack (d : Current l v entry s) (h : RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base s) :
    (HashStage.entry ctx s).sp = (frame entry).child := by
  have eq := h.enter.2.2.2.2.2.1
  rw [HashStage.entry,eq,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem reduceStack (d : Current l v entry s) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base s) :
    (Reduction.entry ctx s).sp = (frame entry).child := by
  have eq := h.enter.2.2.2.2.2.1
  rw [Reduction.entry,eq,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem hashAway (d : Current l v entry s) (h : RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base s)
    (space : Caller.Space l v (frame entry)) :
    (NativeHash.stackArea (HashStage.fast ctx) (HashStage.entry ctx s)).Disjoint (l.scratch v) := by
  have stack := hashStack d h
  unfold NativeHash.stackArea
  split
  · rw [stack]
    exact space.scratchChild (d := 128) (by change 128 ≤ 3856;decide)
  · change (⟨(HashStage.entry ctx s).sp - 416#64,416⟩ : Region).Disjoint _
    rw [stack]
    exact space.scratchChild (d := 416) (by change 416 ≤ 3856;decide)

theorem reduceAway (d : Current l v entry s) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base s)
    (space : Caller.Space l v (frame entry)) :
    (Crypto.Kzg.FrFromDigest.ARM64.stackRegion (Reduction.entry ctx s)).Disjoint (l.scratch v) := by
  change (⟨(Reduction.entry ctx s).sp - 128#64,128⟩ : Region).Disjoint _
  rw [reduceStack d h]
  exact space.scratchChild (d := 128) (by change 128 ≤ 3856;decide)

def Written.site (d : Written ctx l v entry s) (g : HashAccess ctx a s)
    (space : Caller.Space l v (frame entry)) : HashStage.Site ctx (l.scratch v) v.blobs.size a s :=
  let front := d.start g.args
  ⟨front,g.auth,g.resources,hashAway d.toCurrent front space⟩

#print axioms Written.start
#print axioms hashStack
#print axioms reduceStack
#print axioms hashAway
#print axioms reduceAway
#print axioms Written.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
