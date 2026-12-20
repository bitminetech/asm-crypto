import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordFinish
import Proofs.KzgVerifyBlobKzgProofBatch.CallerWindow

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

structure RandomAccess (ctx : Context) (reduce : Bool) (s : CPU) : Prop extends Installed ctx s where
  read : (Access.read (s.reg 2 + 24) .double).permitted s.mem = true

structure HashAccess (ctx : Context) (a : Batch) (s : CPU) : Prop where
  args : RandomAccess ctx false s
  resources : NativeHash.Resources (HashStage.target ctx) (Transcript.request a)
    (HashStage.entry ctx s)

theorem Written.start (d : Written ctx l v entry s) (g : RandomAccess ctx false s) :
    RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base s := by
  exact ⟨fun _ => d.buffer,d.cursor,by simp,g.profile,d.pc,g.code,g.entry,g.read⟩

theorem hashStack (d : Current l v entry s) (h : RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base s) :
    (HashStage.entry ctx s).reg 2 = (frame entry).child := by
  have eq := h.enter.2.2.2.2.2.1
  rw [HashStage.entry,eq,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem reduceStack (d : Current l v entry s) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base s) :
    (Reduction.entry ctx s).reg 2 = (frame entry).child := by
  have eq := h.enter.2.2.2.2.2.1
  rw [Reduction.entry,eq,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem hashAway (d : Current l v entry s) (h : RandomArgs.Start false (l.scratch v) v.blobs.size ctx.profile ctx.base s)
    (space : Caller.Space l v (frame entry)) :
    (NativeHash.stackArea (HashStage.entry ctx s)).Disjoint (l.scratch v) := by
  have stack := hashStack d h
  change (⟨(HashStage.entry ctx s).reg 2 - 480#64,480⟩ : Region).Disjoint _
  rw [stack]
  exact space.scratchChild (d := 480) (by change 480 ≤ 3904;decide)

theorem reduceAway (d : Current l v entry s) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base s)
    (space : Caller.Space l v (frame entry)) :
    (Crypto.Kzg.FrFromDigest.RISCV64.stackRegion (Reduction.entry ctx s)).Disjoint (l.scratch v) := by
  change (⟨(Reduction.entry ctx s).reg 2 - 224#64,224⟩ : Region).Disjoint _
  rw [reduceStack d h]
  exact space.scratchChild (d := 224) (by change 224 ≤ 3904;decide)

def Written.site (d : Written ctx l v entry s) (g : HashAccess ctx a s)
    (space : Caller.Space l v (frame entry)) : HashStage.Site ctx (l.scratch v) v.blobs.size a s :=
  let front := d.start g.args
  ⟨front,g.resources,hashAway d.toCurrent front space⟩

#print axioms Written.start
#print axioms hashStack
#print axioms reduceStack
#print axioms hashAway
#print axioms reduceAway
#print axioms Written.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
