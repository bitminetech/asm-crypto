import Proofs.KzgVerifyCellKzgProofBatch.Publication
import Proofs.KzgVerifyCellKzgProofBatch.RISCVJourneyInputs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (Access)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)


variable {img : Crypto.Kzg.CellChallenge.RISCV64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

structure Result (l : Layout) (v : Input) (u s : CPU) : Prop where
  restored : Restored u s
  answer : Publication l v u.mem s.mem (s.reg 10)

theorem Journey.result {xs} (r : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) : Result l v u s := by
  obtain ⟨back,val,eq,word⟩ := r.outcome d
  exact ⟨back,publication val eq word (r.unpublished d) (r.preserveInputs d)⟩

theorem Plan.executions (d : Plan img rom outer c l v u) (e : Plan img rom other c l v w)
    (sp : u.reg 2 = w.reg 2) :
    ∃ xs s t, List.length xs ≤ limit c v ∧
      Journey img rom outer c l v u xs s ∧ Journey img rom other c l v w xs t ∧
      Result l v u s ∧ Result l v w t := by
  obtain ⟨xs,s,t,b,f⟩ := d.paired e sp
  exact ⟨xs,s,t,b.bound,b,f,b.result d,f.result e⟩

#print axioms Journey.result
#print axioms Plan.executions
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
