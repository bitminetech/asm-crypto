import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationRun
import Proofs.KzgComputeCells.ARMFrame

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Baseline (Address)
open Crypto.Kzg.ComputeCells.ARM64 (Holds Unwritten linked_keeps reversal_keeps)

theorem Scheduled.keeps {base : Address} {a : Call base}
    {env : Ambient a} {out : State} {p : Address}
    {inner es : List InstructionObservation}
    (run : Scheduled a env inner es out) (h : Holds env.memory p) (off : Unwritten p es) :
    out.mem.cells p = a.cpu.mem.cells p := by
  cases run with
  | phases first root wrap bit third launch path limit =>
    exact (linked_keeps path.path h off.right).trans
       ((linked_keeps third.run h off.left.right).trans
        ((reversal_keeps bit.scheduled h off.left.left.right).trans
         ((linked_keeps wrap.run h off.left.left.left.right).trans
          ((linked_keeps root.scheduled h off.left.left.left.left.right).trans
           (linked_keeps first.scheduled h off.left.left.left.left.left)))))

#print axioms Scheduled.keeps
end Crypto.Kzg.Interpolate.ARM64
