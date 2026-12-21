import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformRoots
import Proofs.KzgBatchInverse.ARMEqual
import Proofs.KzgEvalToCoeff.ARMNested
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationView

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Reciprocals
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchInverse.ARM64
open Crypto.Kzg.BatchInverse (words Request reference)
open Transform (Back Log)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)
variable {root : Crypto.Baseline.Address} {t v : State} {log : Log}

structure Run {root : Crypto.Baseline.Address} (a : Call root) (log : Log) (t : State) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (imageAt root) a.cpu log t
  back : Back a.cpu t
  frame : ∀ p, ¬(layoutAt a.cpu).area.Contains p →
    ¬(request a.cpu).dest.Contains p → t.mem.cells p = a.cpu.mem.cells p
  output : (request a.cpu).outputs t.mem = BatchInverse.reference ((request a.cpu).inputs a.cpu.mem)

open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

private theorem request_eq (c : Call root) : request c.localCPU = request c.cpu := by
  simp only [request,Request.read,args,Call.localCPU,restrictedCPU,view_mem,view_reg,restricted_read64]

private theorem inputs_eq (c : Call root) (r : Request) :
    r.inputs c.localCPU.mem = r.inputs c.cpu.mem := by
  simp only [Request.inputs,Call.localCPU,restrictedCPU,view_mem,Interpolate.RISCV64.viewWords]

theorem restore (a : Call root)
    (path : Crypto.ARM64.Linked.LinkedExecution (imageAt root) a.localCPU log v)
    (out : Result a.localCPU v) :
    ∃ t, Run a log t := by
  obtain ⟨t,run,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := scopeAt root a.cpu) path a.cpu rfl
  subst v
  have ret : Back a.cpu t :=
    ⟨out.pc,out.stack,out.live,out.saved 2,out.saved 3,out.saved 4,out.saved 5,out.saved 6,out.saved 7,out.saved 8,out.saved 9,out.saved 10,out.saved 11⟩
  refine ⟨t,run,ret,fun p hf hr => frame p (fun hit => hit.elim hf hr),?_⟩
  have eq := out.output
  change (request a.localCPU).outputs (restrictedCPU (scopeAt root a.cpu) t).mem =
    BatchInverse.reference ((request a.localCPU).inputs a.localCPU.mem) at eq
  rw [request_eq,inputs_eq] at eq
  simpa only [Request.outputs,restrictedCPU,view_mem,Interpolate.RISCV64.viewWords] using eq

theorem pair (a b : Call root) (same : SameCaller a b) :
    ∃ log : Log, ∃ m n, Run a log m ∧ Run b log n ∧ log.length ≤ instructionBound (request a.cpu) := by
  have pub : Public ⟨a.localCPU⟩ ⟨b.localCPU⟩ :=
    ⟨same.1.base,same.1.stack,(request_eq a).trans (same.1.req.trans (request_eq b).symm)⟩
  have inputs : (request a.localCPU).inputs a.localCPU.mem = (request b.localCPU).inputs b.localCPU.mem := by
    rw [request_eq,request_eq,inputs_eq,inputs_eq]
    exact same.2.2
  obtain ⟨_,_,log,p,q,le,r,d⟩ := local_pair pub a.invocation b.invocation same.2.1 inputs
  change log.length ≤ instructionBound (request a.localCPU) at le
  rw [request_eq] at le
  change Crypto.ARM64.Linked.LinkedExecution (imageAt a.cpu.pc) a.localCPU log _ at p
  change Crypto.ARM64.Linked.LinkedExecution (imageAt b.cpu.pc) b.localCPU log _ at q
  rw [a.pc] at p
  rw [b.pc] at q
  obtain ⟨m,left⟩ := restore a p r
  obtain ⟨n,right⟩ := restore b q d
  exact ⟨_,_,_,left,right,le⟩

#print axioms restore
#print axioms pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Reciprocals
