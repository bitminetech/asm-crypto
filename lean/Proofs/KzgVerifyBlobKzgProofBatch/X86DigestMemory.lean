import Proofs.KzgVerifyBlobKzgProofBatch.X86DigestRegisters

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

open Crypto.Kzg.FrFromDigest.X86_64 (outputRegion scope)

theorem reduceFrame {base : Address} {g : Reduction.Grant base s} (ran : Reduction.Run g body t)
    (q : Address) (stack : ¬(Crypto.Kzg.FrFromDigest.X86_64.ownedStack s).Contains q)
    (miss : ¬(outputRegion s).Contains q) :
    (Crypto.X86_64.byteView t.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q := by
  have no : ¬(scope base s).exclusive q := fun bad => bad.elim stack miss
  obtain ⟨run,rfl⟩ := ran
  rcases g with ⟨child,rfl⟩
  exact congrArg (fun b => some (none,b)) (run.linked.keeps_unwritable q (fun w => no w.2))

theorem reduceEffect {h : Reduction.Site ctx (l.scratch v) v.blobs.size s} (done : Reduction.Complete v a h xs body t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) :
    Caller.Effect l v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) := by
  have stack := reduceStack d h.start
  have dst : (Reduction.entry ctx s).regs.get .rsi = (Transcript.randomSlot (l.scratch v)).base :=
    h.start.enter.2.2.2.2.1
  have out : outputRegion (Reduction.entry ctx s) = Transcript.randomSlot (l.scratch v) :=
    congrArg (fun p => (⟨p,32⟩ : Region)) dst
  apply space.slot (depth := 136) (by change 136 ≤ 3688; decide) (Caller.randomSlot (l := l) (v := v) valid.ready)
  intro q stackMiss slot miss
  refine Eq.trans ?_ (show (Crypto.X86_64.byteView (Reduction.entry ctx s).mem).cells q = (Crypto.X86_64.byteView s.mem).cells q by
    unfold Reduction.entry
    rw [h.start.enter.2.2.2.2.2.2.1,byteView_write64]
    apply BlsPairingCheck.outside_store _ _ h.start.safe
    rw [PointArgs.sp,d.stack]
    exact slot)
  apply reduceFrame done.run
  · change ¬(⟨(Reduction.entry ctx s).regs.get .rsp - 136#64,136⟩ : Region).Contains q
    rw [stack]
    exact stackMiss
  · rw [out]
    exact miss

theorem hashEffect {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) :
    Caller.Effect l v (frame entry) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) := by
  have stack := hashStack d h.start
  have dst : (HashStage.entry ctx s).regs.get .rsi = (Transcript.digest (l.scratch v) v.blobs.size).base :=
    h.start.enter.2.2.2.2.1
  have out : Crypto.X86_64.outputRegion (HashStage.entry ctx s) = Transcript.digest (l.scratch v) v.blobs.size :=
    congrArg (fun p => (⟨p,32⟩ : Region)) dst
  cases quick : HashStage.fast ctx with
  | false =>
    apply space.slot (depth := 504) (by change 504 ≤ 3688; decide) (Caller.digestSlot (l := l) (v := v) valid.ready)
    intro q stackMiss slot miss
    refine Eq.trans ?_ (show (Crypto.X86_64.byteView (HashStage.entry ctx s).mem).cells q = (Crypto.X86_64.byteView s.mem).cells q by
      unfold HashStage.entry
      rw [h.start.enter.2.2.2.2.2.2.1,byteView_write64]
      apply BlsPairingCheck.outside_store _ _ h.start.safe
      rw [PointArgs.sp,d.stack]
      exact slot)
    apply done.hash.returns.frame
    · rw [quick]
      change ¬(⟨(HashStage.entry ctx s).regs.get .rsp - 504#64,512⟩ : Region).Contains q
      rw [stack]
      intro hit
      exact (Caller.window space.room (d := 504) (len := 512)
        (by change 504 ≤ 3688; decide) (by change 512 ≤ 504 + 8; decide) hit).elim stackMiss slot
    · rw [out]
      exact miss
  | true =>
    apply space.slot (depth := 136) (by change 136 ≤ 3688; decide) (Caller.digestSlot (l := l) (v := v) valid.ready)
    intro q stackMiss slot miss
    refine Eq.trans ?_ (show (Crypto.X86_64.byteView (HashStage.entry ctx s).mem).cells q = (Crypto.X86_64.byteView s.mem).cells q by
      unfold HashStage.entry
      rw [h.start.enter.2.2.2.2.2.2.1,byteView_write64]
      apply BlsPairingCheck.outside_store _ _ h.start.safe
      rw [PointArgs.sp,d.stack]
      exact slot)
    apply done.hash.returns.frame
    · rw [quick]
      change ¬(⟨(HashStage.entry ctx s).regs.get .rsp - 136#64,136⟩ : Region).Contains q
      rw [stack]
      exact stackMiss
    · rw [out]
      exact miss

#print axioms reduceFrame
#print axioms reduceEffect
#print axioms hashEffect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
