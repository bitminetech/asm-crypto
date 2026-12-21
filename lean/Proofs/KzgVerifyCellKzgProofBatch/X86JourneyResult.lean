import Proofs.KzgVerifyCellKzgProofBatch.Publication
import Proofs.KzgVerifyCellKzgProofBatch.X86JourneyInputs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {img : Crypto.Kzg.CellChallenge.X86_64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}



structure Result (l : Layout) (v : Input) (u s : Cpu) : Prop where
  restored : Restored u s
  answer : Publication l v (byteView u.mem) (byteView s.mem) (s.regs.get .rax)

theorem Journey.result {xs} (r : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) : Result l v u s := by
  obtain ⟨back,val,eq,word⟩ := r.outcome d
  exact ⟨back,publication val eq word (r.unpublished d) (r.preserveInputs d)⟩

theorem Plan.executions (d : Plan img rom outer c l v u) (e : Plan img rom other c l v w)
    (sp : u.regs.get .rsp = w.regs.get .rsp) :
    ∃ xs s t, List.length xs ≤ limit img c v ∧
      Journey img rom outer c l v u xs s ∧ Journey img rom other c l v w xs t ∧
      Result l v u s ∧ Result l v w t := by
  obtain ⟨xs,s,t,b,f⟩ := d.paired e sp
  exact ⟨xs,s,t,b.bound,b,f,b.result d,f.result e⟩

#print axioms Journey.result
#print axioms Plan.executions
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
