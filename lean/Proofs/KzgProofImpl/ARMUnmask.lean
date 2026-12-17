import Proofs.KzgProofImpl.ARMBack
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp12Mul.ARM64 (view_mem)
variable {es fs : List InstructionObservation}

theorem Transit.unmask_eval (a : Transit c .evaluate s u es)
    (run : (evalCtx u).Path (evalCtx u).entry fs v) (res : Evaluate.ARM64.Result (evalCtx u).entry v) :
    ∃ t, c.Path u fs t ∧ Evaluate.ARM64.Result u t ∧
      ReturnFrame c.req c.frame (view u) (view t) c.req.eval.writable := by
  obtain ⟨t,path,eq,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := evalWindow u) run u rfl
  subst v
  have r : Evaluate.ARM64.request (evalCtx u).entry = Evaluate.ARM64.request u := rfl
  refine ⟨t,?_,⟨?_,res.status,res.pc,res.stack,res.live,res.saved⟩,a.eval_frame (fun p hp no => frame p (fun x => x.elim hp no))⟩
  · apply embed_eval
    change LinkedExecution (Evaluate.ARM64.imageAt u.pc) u fs t at path
    rw [a.push.pc] at path
    exact path
  · have h := res.output
    rw [r,Evaluate.ARM64.view,Evaluate.ARM64.view,Evaluate.Request.answer,Evaluate.Request.polynomial,Evaluate.Request.atZ,eval_words] at h
    simp only [residue,readLimbs,evalCtx,view_mem,restricted_read64] at h
    exact h

theorem Transit.unmask_hit (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.readReg64 .x27 = (slot c.req.quotient i).base) (hi : i < 4096)
    (run : (hitCtx u).Path (hitCtx u).entry fs v) (res : QuotientInDomain.ARM64.Result (hitCtx u).entry v) :
    ∃ t, c.Path u fs t ∧ QuotientInDomain.ARM64.Result u t ∧
      ReturnFrame c.req c.frame (view u) (view t) (c.req.hit i).writable := by
  obtain ⟨t,path,eq,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := hitWindow u) run u rfl
  subst v
  have r : QuotientInDomain.ARM64.request (hitCtx u).entry = QuotientInDomain.ARM64.request u := rfl
  refine ⟨t,?_,⟨?_,res.status,res.pc,res.stack,res.live,res.saved⟩,a.hit_frame i₀ off hi (fun p hp no => frame p (fun x => x.elim hp no))⟩
  · apply embed_hit
    change LinkedExecution (QuotientInDomain.ARM64.imageAt u.pc) u fs t at path
    rw [a.push.pc] at path
    exact path
  · have h := res.output
    rw [r,QuotientInDomain.ARM64.view,QuotientInDomain.ARM64.view,QuotientInDomain.Request.answer,hit_words] at h
    simp only [residue,readLimbs,hitCtx,view_mem,restricted_read64] at h
    exact h

end Crypto.Kzg.ProofImpl.ARM64
