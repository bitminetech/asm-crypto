import Proofs.KzgVerifyCellKzgProofBatch.Publication
import Proofs.KzgVerifyCellKzgProofBatch.ARMJourneyInputs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)


variable {img : Crypto.Kzg.CellChallenge.ARM64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}



structure Result (l : Layout) (v : Input) (u s : State) : Prop where
  restored : Restored u s
  answer : Publication l v u.mem s.mem (s.readReg64 .x0)

theorem Journey.result {xs} (r : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) : Result l v u s := by
  obtain ⟨back,val,eq,word⟩ := r.outcome d
  exact ⟨back,publication val eq word (r.unpublished d) (r.preserveInputs d)⟩

theorem Plan.executions (d : Plan img rom outer c l v u) (e : Plan img rom other c l v w)
    (sp : u.sp = w.sp) (ret : u.readReg64 .lr = w.readReg64 .lr) :
    ∃ xs s t, List.length xs ≤ limit img c l v u ∧
      Journey img rom outer c l v u xs s ∧ Journey img rom other c l v w xs t ∧
      Result l v u s ∧ Result l v w t := by
  have back := Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.savedLink
  have links := (back u).trans (ret.trans (back w).symm)
  obtain ⟨xs,s,t,b,f⟩ := d.paired e sp links
  exact ⟨xs,s,t,b.bound,b,f,b.result d,f.result e⟩

#print axioms Journey.result
#print axioms Plan.executions
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
