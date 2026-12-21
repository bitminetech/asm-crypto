import Proofs.KzgVerifyCellKzgProofBatch.ARMEpilogue
import Proofs.KzgVerifyCellKzgProofBatch.ARMVerdictFrame
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : State}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.ARM64 (instructionBound)

variable {totals setup callLog domain : Events} {z : State}



variable {events : Events} {m : Crypto.ARM64.CallFrame.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.Kzg.BatchImages.ARM64

structure SavedExit (u s : State) : Prop where
  link : s.mem.read64 (u.sp - 96#64 + 8#64) = (frameMem u 96).read64 (u.sp - 96#64 + 8#64)
  slots : ∀ i : Fin 12, s.mem.read64 (u.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = (frameMem u 96).read64 (u.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))

structure PublishedExit (l : Layout) (v : Input) (u s : State) : Prop where
  value : s.readReg64 .x0 = 0
  answer : Finish.Answer l v s
  live : s.status = .Running
  top : s.sp = u.sp
  ret : s.pc = (frameMem u 96).read64 (u.sp - 96#64 + 8#64)
  saved : ∀ i : Fin 12, s.readReg64 (savedRegister i.val) = (frameMem u 96).read64 (u.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))

theorem Verdict.landing (r : Verdict j rom a events m) :
    frameBase .cell m.cpu = u.sp - 96#64 := by
  unfold frameBase
  rw [r.stackPost.1]
  change u.sp - 240#64 + 144#64 = _
  bv_omega

theorem Verdict.publish (r : Verdict j rom a events m) (d : PacketPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (save : SavedExit u m.cpu) (read : ExitTrace.Readable m.cpu) :
    PublishedExit l v u (Epilogue.finish m.cpu) ∧ (Epilogue.finish m.cpu).mem = m.cpu.mem := by
  obtain ⟨pos,ans⟩ := r.answer d ok
  obtain ⟨_,val,out,live,top,ret,mem,saved⟩ :=
    Finish.returned pos ans r.stackPost.2 read.1 read.2
  refine ⟨⟨val,out,live,top.trans ?_,ret.trans ?_,?_⟩,mem⟩
  · rw [r.landing]
    bv_omega
  · rw [r.landing,save.link]
  · intro i
    refine (saved i).trans ?_
    rw [r.landing,save.slots]

#print axioms Verdict.landing
#print axioms Verdict.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
