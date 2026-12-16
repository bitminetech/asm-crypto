import Proofs.KzgQuotientInDomain.ARMWindow

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {d e : BatchInverse.ARM64.Context} {s : State} {es : List (InstructionObservation)}

structure BatchRun (d : BatchInverse.ARM64.Context) (out : State) (es : List (InstructionObservation)) : Prop where
  path : d.Path d.entry es out
  result : BatchInverse.ARM64.Result d.entry out
  stable : BatchInverse.Unchanged d.req d.frame (view d.entry) (view out)

theorem unmask (path : (masked d).Path (masked d).entry es s)
    (res : BatchInverse.ARM64.Result (masked d).entry s) : ∃ t, BatchRun d t es := by
  obtain ⟨out,actual,eq,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := window d.frame d.req) path d.entry rfl
  subst s
  refine ⟨out,actual,⟨?_,res.status,res.pc,res.stack,res.live,res.saved⟩,
    fun p hf hd => frame p (fun h => h.elim hf hd)⟩
  have answer := res.output
  change (masked d).req.outputs (Crypto.BlsFp6Mul.RISCV64.restrictMem (window d.frame d.req) out.mem) =
    BatchInverse.reference ((masked d).req.inputs (masked d).entry.mem) at answer
  rw [masked_req,masked_mem,BatchInverse.Request.outputs,BatchInverse.Request.inputs,
    window_words,window_words] at answer
  exact answer

theorem mask_inputs (d : BatchInverse.ARM64.Context) :
    (masked d).req.inputs (view (masked d).entry) = d.req.inputs (view d.entry) := by
  rw [masked_req,view,masked_mem,BatchInverse.Request.inputs,window_words]
  rfl

theorem isolated_pair (same : BatchInverse.ARM64.Public d e)
    (left : BatchInverse.ARM64.Resources (masked d)) (right : BatchInverse.ARM64.Resources (masked e))
    (lr : d.entry.readReg64 .lr = e.entry.readReg64 .lr)
    (data : d.req.inputs (view d.entry) = e.req.inputs (view e.entry)) :
    ∃ u v es, BatchRun d u es ∧ BatchRun e v es ∧ es.length ≤ BatchInverse.ARM64.instructionBound d.req := by
  have publicArgs : BatchInverse.ARM64.Public (masked d) (masked e) :=
    ⟨same.base,same.stack,(masked_req d).trans (same.req.trans (masked_req e).symm)⟩
  obtain ⟨u,v,ev,a,b,len,x,y⟩ := BatchInverse.ARM64.local_pair publicArgs left right lr
    ((mask_inputs d).trans (data.trans (mask_inputs e).symm))
  obtain ⟨i,j⟩ := unmask a x
  obtain ⟨k,l⟩ := unmask b y
  rw [masked_req] at len
  exact ⟨i,k,ev,j,l,len⟩

end Crypto.Kzg.QuotientInDomain.ARM64
