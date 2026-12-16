import Proofs.KzgQuotientInDomain.RISCVWindow

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {d e : BatchInverse.RISCV64.Context} {s : CPU} {es : List (List Access)}

structure BatchRun (d : BatchInverse.RISCV64.Context) (out : CPU) (es : List (List Access)) : Prop where
  path : d.Path d.entry es out
  result : BatchInverse.RISCV64.Result d.entry out
  stable : BatchInverse.Unchanged d.req d.frame (view d.entry) (view out)

theorem unmask (path : (masked d).Path (masked d).entry es s)
    (res : BatchInverse.RISCV64.Result (masked d).entry s) : ∃ t, BatchRun d t es := by
  obtain ⟨out,actual,eq,frame⟩ := Crypto.BlsG1Mul.Standard.RISCV64.restore_replay
    (scope := window d.frame d.req) path d.entry rfl
  subst s
  refine ⟨out,actual,⟨?_,res.status,res.pc,res.stack,res.saved⟩,
    fun p hf hd => frame p (fun h => h.elim hf hd)⟩
  have answer := res.output
  change (masked d).req.outputs (Crypto.BlsFp6Mul.RISCV64.restrictMem (window d.frame d.req) out.mem) =
    BatchInverse.reference ((masked d).req.inputs (masked d).entry.mem) at answer
  rw [masked_req,masked_mem,BatchInverse.Request.outputs,BatchInverse.Request.inputs,
    window_words,window_words] at answer
  exact answer

theorem mask_inputs (d : BatchInverse.RISCV64.Context) :
    (masked d).req.inputs (view (masked d).entry) = d.req.inputs (view d.entry) := by
  rw [masked_req,view,masked_mem,BatchInverse.Request.inputs,window_words]
  rfl

theorem isolated_pair (same : BatchInverse.RISCV64.Public d e)
    (left : BatchInverse.RISCV64.Resources (masked d)) (right : BatchInverse.RISCV64.Resources (masked e))
    (data : d.req.inputs (view d.entry) = e.req.inputs (view e.entry)) :
    ∃ u v es, BatchRun d u es ∧ BatchRun e v es ∧ es.length ≤ BatchInverse.RISCV64.instructionBound d.req := by
  have publicArgs : BatchInverse.RISCV64.Public (masked d) (masked e) :=
    ⟨same.base,same.stack,(masked_req d).trans (same.req.trans (masked_req e).symm)⟩
  obtain ⟨u,v,ev,a,b,len,x,y⟩ := BatchInverse.RISCV64.local_pair publicArgs left right
    ((mask_inputs d).trans (data.trans (mask_inputs e).symm))
  obtain ⟨i,j⟩ := unmask a x
  obtain ⟨k,l⟩ := unmask b y
  rw [masked_req] at len
  exact ⟨i,k,ev,j,l,len⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
