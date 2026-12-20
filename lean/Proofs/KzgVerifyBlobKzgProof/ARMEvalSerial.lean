import Proofs.KzgEvaluate.ARMEqual
import Proofs.KzgVerifyBlobKzgProof.ARMHashSerial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.BlsHashToG2Point (Retained)
open private paired_local inputs_eq request_eq from Proofs.KzgEvaluate.ARMEqual

variable {base : Address}
structure BlobRun (c : Call base) (out : State) (e : List InstructionObservation) : Prop where
  run : LinkedExecution (imageAt base) c.cpu e out
  result : Result c.cpu out
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

theorem BlobRun.access {c : Call base} {t e} (h : BlobRun c t e) : Retained c.cpu.mem t.mem :=
  ⟨funext h.run.keeps_permissions,Crypto.Kzg.Challenge.ARM64.linked_readable h.run⟩

private theorem liftEval (c : Call base) {t e} (run : LinkedExecution (imageAt base) c.localCPU e t)
    (r : Result c.localCPU t) : ∃ out, BlobRun c out e := by
  obtain ⟨full,path,eq,f⟩ := restore_linked_path run c.cpu rfl
  rw [eq] at r
  refine ⟨full,path,⟨?_,r.status,r.pc,r.stack,r.live,r.saved⟩,f⟩
  have h := r.output
  change residue (restrictedCPU (scopeAt base c.cpu) full).mem (request c.localCPU).result =
    FrInverse.encodeValue ((request c.localCPU).answer c.localCPU.mem) at h
  rw [request_eq,Request.answer,Request.polynomial,inputs_eq] at h
  simpa only [view,Request.answer,Request.polynomial,Request.atZ,residue,readLimbs,Call.localCPU,
    restrictedCPU,view_mem,restricted_read64] using h

theorem eval_pair (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, BlobRun a u e ∧ BlobRun b v e ∧ e.length ≤ instructionBound ⟨a.localCPU⟩ := by
  obtain ⟨_,_,e,p,q,n,x,y⟩ := paired_local a b same
  obtain ⟨u,left⟩ := liftEval a p x
  obtain ⟨v,right⟩ := liftEval b q y
  exact ⟨u,v,e,left,right,n⟩

#print axioms BlobRun.access
#print axioms eval_pair

end Crypto.Kzg.Evaluate.ARM64
