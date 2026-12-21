import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformRoots
import Proofs.KzgEvalToCoeff.ARMNested
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationView

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Fourier
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.Fft.ARM64
open Crypto.Kzg.BatchInverse (words)
open Transform (Back Log)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)
variable {root : Crypto.Baseline.Address} {t v : State} {log : Log}

structure Run {root : Crypto.Baseline.Address} (a : Call root) (log : Log) (t : State) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (imageAt root) a.cpu log t
  back : Back a.cpu t
  frame : ∀ p, ¬(layoutAt a.cpu).area.Contains p →
    ¬(request a.cpu a.k a.inverse).state.Contains p → t.mem.cells p = a.cpu.mem.cells p
  output : words (request a.cpu a.k a.inverse).state t.mem 0 (request a.cpu a.k a.inverse).n =
    (request a.cpu a.k a.inverse).answer a.cpu.mem

theorem restore (a : Call root)
    (path : Crypto.ARM64.Linked.LinkedExecution (imageAt root) a.localCPU log v)
    (out : Result ⟨a.localCPU,a.k,a.inverse⟩ v) :
    ∃ t, Run a log t := by
  obtain ⟨t,run,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := scopeAt root a.cpu a.k a.inverse) path a.cpu rfl
  subst v
  have ret : Back a.cpu t :=
    ⟨out.pc,out.stack,out.live,out.saved 2,out.saved 3,out.saved 4,out.saved 5,out.saved 6,
      out.saved 7,out.saved 8,out.saved 9,out.saved 10,out.saved 11⟩
  refine ⟨t,run,ret,fun p hf hr => frame p (fun hit => hit.elim hf hr),?_⟩
  have eq := out.output
  simpa only [Context.req,Call.localCPU,restrictedCPU,view,request,view_reg,view_mem,
    Fft.Request.answer,Interpolate.RISCV64.viewWords] using eq

theorem pair (a b : Call root) (same : SameCaller a b) :
    ∃ log : Log, ∃ m n, Run a log m ∧ Run b log n ∧ log.length ≤ instructionBound a.k := by
  obtain ⟨_,_,log,p,q,le,r,d⟩ := Nested.paired_local a b same
  obtain ⟨m,left⟩ := restore a p r
  obtain ⟨n,right⟩ := restore b q d
  exact ⟨_,_,_,left,right,le⟩

#print axioms restore
#print axioms pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Fourier
