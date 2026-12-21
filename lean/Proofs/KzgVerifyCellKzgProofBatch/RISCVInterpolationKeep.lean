import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationFrame
import Proofs.KzgComputeCells.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Address)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds Unwritten sail_keeps fft_keeps)
open private Crypto.Kzg.ComputeCells.RISCV64.wrap Crypto.Kzg.ComputeCells.RISCV64.liftPoly from Proofs.KzgComputeCells.RISCVFrame
open Crypto.Kzg.ComputeCells.RISCV64 (wrap liftPoly)

variable {base : Addr} {a b : FullCall base}
  {x : FullEnvironment base a.cpu} {y : FullEnvironment base b.cpu}
  {log : List (List Access)} {t : CPU}

theorem Native.keeps {p : Address} (run : Native a x log t)
    (h : Holds x.toEnvironment.schedule p) (free : ¬(fullScope base a.cpu).exclusive p) :
    t.mem.cells p = a.cpu.mem.cells p := by
  obtain ⟨before,inv,scale,rfl,⟨r⟩⟩ := run
  have off : Unwritten p (traceOf base a.cpu before inv scale) :=
    fun item hit access member bad => free ((r.safe.2 item hit access member).2.1 p bad)
  exact (sail_keeps r.last.ran wrap h off.right).trans
    ((sail_keeps r.shift.path liftPoly h off.left.right).trans
    ((sail_keeps r.second.ran wrap h off.left.left.right).trans
    ((sail_keeps r.inverse.path wrap h off.left.left.left.right).trans
    ((sail_keeps r.first.ran wrap h off.left.left.left.left.right).trans
    (r.early.keeps h off.left.left.left.left.left)))))

#print axioms Native.keeps
end Crypto.Kzg.Interpolate.RISCV64
