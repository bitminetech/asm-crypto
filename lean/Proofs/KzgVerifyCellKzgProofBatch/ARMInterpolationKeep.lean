import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationFrame
import Proofs.KzgComputeCells.ARMFrame

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Baseline (Address)
open Crypto.Kzg.ComputeCells.ARM64 (Holds Unwritten linked_keeps reversal_keeps)

variable {base : Word} {a b : FullCall base}
  {x : Context a} {y : Context b}
  {log : List InstructionObservation} {t : State}

theorem Native.keeps {p : Address} (run : Native a x log t)
    (h : Holds x.memory p) (free : ¬(fullScope base a.cpu).exclusive p) :
    t.mem.cells p = a.cpu.mem.cells p := by
  obtain ⟨before,inv,scale,rfl,⟨r⟩⟩ := run
  have off : Unwritten p (traceOf base a.cpu before inv scale) :=
    fun item hit bad => free ((r.safe.2 item hit).2.1 p bad)
  exact (linked_keeps r.last.scheduled h off.right).trans
    ((linked_keeps r.shift.path h off.left.right).trans
    ((linked_keeps r.second.path h off.left.left.right).trans
    ((linked_keeps r.inverse.path h off.left.left.left.right).trans
    ((linked_keeps r.first.path h off.left.left.left.left.right).trans
    (r.early.keeps h off.left.left.left.left.left)))))

#print axioms Native.keeps
end Crypto.Kzg.Interpolate.ARM64
