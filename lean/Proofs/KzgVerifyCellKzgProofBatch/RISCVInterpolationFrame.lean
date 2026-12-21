import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationRun
import Proofs.KzgComputeCells.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Address)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds Unwritten sail_keeps fft_keeps)
open private Crypto.Kzg.ComputeCells.RISCV64.wrap Crypto.Kzg.ComputeCells.RISCV64.liftPoly from Proofs.KzgComputeCells.RISCVFrame
open Crypto.Kzg.ComputeCells.RISCV64 (wrap liftPoly)

theorem Scheduled.keeps {base : Address} {a : Call base}
    {env : Environment base a.cpu} {out : CPU} {p : Address}
    {es : List (List Access)}
    (run : Scheduled a env es out) (h : Holds env.schedule p) (off : Unwritten p es) :
    out.mem.cells p = a.cpu.mem.cells p := by
  cases run with
  | phases first root second bit third launch run path stable alive =>
    exact (fft_keeps path h off.right).trans
       ((sail_keeps third.ran wrap h off.left.right).trans
        ((sail_keeps bit.ran liftPoly h off.left.left.right).trans
         ((sail_keeps second.ran wrap h off.left.left.left.right).trans
          ((sail_keeps root.ran (fun x => ⟨x,rfl,rfl⟩) h off.left.left.left.left.right).trans
           (sail_keeps first.ran wrap h off.left.left.left.left.left)))))

#print axioms Scheduled.keeps
end Crypto.Kzg.Interpolate.RISCV64
