import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformRoots
import Proofs.KzgBatchInverse.X86Equal
import Proofs.KzgEvalToCoeff.X86Nested

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Reciprocals
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchInverse.X86_64
open Crypto.Kzg.BatchInverse (words Request reference)
open Transform (Back Log)
open Crypto.X86_64 (byteView)
variable {root : Address} {t v : Cpu} {log : Log}

structure Run {root : Address} (a : Caller root) (log : Log) (t : Cpu) : Prop where
  path : a.ctx.Path a.ctx.entry log t
  back : Back a.ctx.entry t
  frame : ∀ p, ¬(layoutAt a.ctx.entry).area.Contains p →
    ¬(a.ctx.req).dest.Contains p → (byteView t.mem).cells p = (byteView a.ctx.entry.mem).cells p
  output : (a.ctx.req).outputs (byteView t.mem) = BatchInverse.reference ((a.ctx.req).inputs (byteView a.ctx.entry.mem))

theorem restore (a : Caller root)
    (path : a.ctx.Path a.ctx.entry log v)
    (out : Result a.ctx.entry v) :
    ∃ t, Run a log t := by
  have frame (p) (no : ¬a.ctx.scope.exclusive p) :=
    Evaluate.X86_64.same_cells (path.keeps_unwritable p (fun w => no (a.rights.write p w)))
  exact ⟨v,path,⟨out.pc,out.stack,out.live,out.saved 0,out.saved 1,out.saved 2,out.saved 3,
    out.saved 4,out.saved 5⟩,fun p hf hr => frame p (fun hit => hit.elim hf hr),out.output⟩

theorem pair (a b : Caller root) (same : SameCaller a b) :
    ∃ log : Log, ∃ m n, Run a log m ∧ Run b log n ∧ log.length ≤ instructionBound a.ctx.req := by
  obtain ⟨_,_,log,p,q,le,r,d⟩ := local_pair same.1 a.resources b.resources same.2
  obtain ⟨m,left⟩ := restore a p r
  obtain ⟨n,right⟩ := restore b q d
  exact ⟨_,_,_,left,right,le⟩

#print axioms restore
#print axioms pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Reciprocals
