import Proofs.KzgVerifyBlobKzgProofBatch.X86ReductionPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomBound

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.RandomStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)

structure Trace where
  header : Events
  records : Records.Trace
  hashArgs : Events
  sha : NativeHash.Log
  reduceArgs : Events
  field : Reduction.Log

def Trace.steps (l : Trace) : Nat :=
  l.header.length + l.records.steps + l.hashArgs.length + l.sha.length + l.reduceArgs.length + l.field.length

def limit (ctx : Context) (sp : Address) (r : Region) (n : Nat) :=
  19 + Records.limit n + 3 + HashStage.bound ctx sp r n + 3 + Crypto.Kzg.FrFromDigest.X86_64.stepBound

structure Support (ctx : Context) (w : Buffers) (v : Input) (a : Batch) (time : Nat) (s : Cpu) where
  header : Header.Setup ctx w v time s
  hash : ∀ {head rows i}, Header.Complete ctx w v a time s head rows i →
    HashStage.Site ctx w.scratch v.blobs.size a i
  reduce : ∀ {head rows i args sha j} (h : Header.Complete ctx w v a time s head rows i),
    HashStage.Complete (v := v) (hash h) args sha j → Reduction.Site ctx w.scratch v.blobs.size j

inductive Run (ctx : Context) (w : Buffers) (v : Input) (a : Batch) (time : Nat) (s : Cpu) :
    Trace → Cpu → Prop where
  | done {head rows i args sha j setup body u}
      {h : HashStage.Site ctx w.scratch v.blobs.size a i}
      {g : Reduction.Site ctx w.scratch v.blobs.size j}
      (written : Header.Complete ctx w v a time s head rows i)
      (hashed : HashStage.Complete (v := v) h args sha j)
      (finished : Reduction.Complete v a g setup body u) :
    Run ctx w v a time s ⟨head,rows,args,sha,setup,body⟩ u

variable {ctx : Context} {w : Buffers} {v : Input} {time : Nat} {a : Batch}
    {s t u : Cpu} {l : Trace}

theorem Run.result (h : Run ctx w v a time s l u) :
    u.rip = ctx.base + 704#64 ∧ PointArgs.sp u = PointArgs.sp s ∧
      Transcript.Randomized v w.scratch (byteView u.mem) a := by
  cases h with
  | done written hashed finished =>
    exact ⟨finished.pc,finished.stack.trans (hashed.stack.trans written.stack),finished.result⟩

theorem Run.bound (h : Run ctx w v a time s l u) (valid : w.Valid v)
    (extent : 24 + 131072*v.blobs.size < 2^64) :
    l.steps ≤ limit ctx (PointArgs.sp s) w.scratch v.blobs.size := by
  cases h with
  | done written hashed finished =>
    have msg := Transcript.layout valid.ready written.records.rows.toPrefix.aligned extent
    have sha := hashed.bound msg
    rw [written.stack] at sha
    simp only [Trace.steps,limit,written.length,hashed.count,finished.count]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_refl _) written.records.cost) (Nat.le_refl _)) sha)
      (Nat.le_refl _)) finished.bound

theorem Support.pair (h : Support ctx w v a time s) (g : Support ctx w v a time t)
    (stack : PointArgs.sp s = PointArgs.sp t) (extent : 24 + 131072*v.blobs.size < 2^64)
    (left : Rows v w.scratch (byteView s.mem) v.blobs.size a)
    (right : Rows v w.scratch (byteView t.mem) v.blobs.size a) :
    ∃ l u z, Run ctx w v a time s l u ∧ Run ctx w v a time t l z := by
  have valid := h.header.loop.valid
  obtain ⟨head,rows,i,j,one,two⟩ := h.header.pair g.header stack left right
  obtain ⟨args,sha,m,n,first,second⟩ :=
    HashStage.paired_hash one two stack valid extent (h.hash one) (g.hash two)
  have sp := one.stack.trans (stack.trans two.stack.symm)
  obtain ⟨setup,body,u,z,p,q⟩ :=
    (h.reduce one first).pair (g.reduce two second) first second sp valid.ready extent
  exact ⟨_,u,z,.done one first p,.done two second q⟩

#print axioms Run.result
#print axioms Run.bound
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.RandomStage
