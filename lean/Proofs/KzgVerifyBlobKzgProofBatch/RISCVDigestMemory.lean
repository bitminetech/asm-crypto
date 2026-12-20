import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestRegisters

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

open Crypto.Kzg.FrFromDigest.RISCV64 (outputRegion scope)

theorem reduceFrame {base : Address} {g : Reduction.Grant base s} (ran : Reduction.Run g body t)
    (q : Address) (stack : ¬(Crypto.Kzg.FrFromDigest.RISCV64.stackRegion s).Contains q)
    (miss : ¬(outputRegion s).Contains q) :
    t.mem.cells q = s.mem.cells q := by
  have no : ¬(scope base s).exclusive q := fun bad => bad.elim miss stack
  obtain ⟨_,_,_,_,_,run,_⟩ := ran
  exact run.frame q no

theorem reduceEffect {h : Reduction.Site ctx (l.scratch v) v.blobs.size s} (done : Reduction.Complete v a h xs body t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) :
    Caller.Effect l v (frame entry) s.mem t.mem := by
  have stack := reduceStack d h.start
  have dst : (Reduction.entry ctx s).reg 11 = (Transcript.randomSlot (l.scratch v)).base :=
    h.start.enter.2.2.2.2.1
  have out : outputRegion (Reduction.entry ctx s) = Transcript.randomSlot (l.scratch v) :=
    congrArg (fun p => (⟨p,32⟩ : Region)) dst
  apply space.slot (depth := 224) (by change 224 ≤ 3904; decide) (Caller.randomSlot (l := l) (v := v) valid.ready)
  intro q stackMiss _slot miss
  refine Eq.trans ?_ (show (Reduction.entry ctx s).mem.cells q = s.mem.cells q by
    unfold Reduction.entry
    rw [h.start.enter.2.2.2.2.2.2])
  apply reduceFrame done.run
  · change ¬(⟨(Reduction.entry ctx s).reg 2 - 224#64,224⟩ : Region).Contains q
    rw [stack]
    exact stackMiss
  · rw [out]
    exact miss

theorem hashEffect {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) :
    Caller.Effect l v (frame entry) s.mem t.mem := by
  have stack := hashStack d h.start
  have dst : (HashStage.entry ctx s).reg 11 = (Transcript.digest (l.scratch v) v.blobs.size).base :=
    h.start.enter.2.2.2.2.1
  have out : Crypto.RISCV64.callerOutput (HashStage.entry ctx s) = Transcript.digest (l.scratch v) v.blobs.size :=
    congrArg (fun p => (⟨p,32⟩ : Region)) dst
  apply space.slot (depth := 480) (by change 480 ≤ 3904; decide) (Caller.digestSlot (l := l) (v := v) valid.ready)
  intro q stackMiss _slot miss
  refine Eq.trans ?_ (show (HashStage.entry ctx s).mem.cells q = s.mem.cells q by
    unfold HashStage.entry
    rw [h.start.enter.2.2.2.2.2.2])
  apply done.hash.returns.frame
  · change ¬(⟨(HashStage.entry ctx s).reg 2 - 480#64,480⟩ : Region).Contains q
    rw [stack]
    exact stackMiss
  · rw [out]
    exact miss

#print axioms reduceFrame
#print axioms reduceEffect
#print axioms hashEffect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
