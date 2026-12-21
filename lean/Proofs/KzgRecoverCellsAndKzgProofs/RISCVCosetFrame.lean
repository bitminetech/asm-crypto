import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFourierRun
import Proofs.KzgCosetFft.RISCVEqual
import Proofs.KzgComputeCells.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Cosets
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.CosetFft.RISCV64
open Crypto.Kzg.ComputeCells.RISCV64 (Holds Unwritten sail_keeps fft_keeps)
open Crypto.RISCV64.SailPort
open private Crypto.Kzg.ComputeCells.RISCV64.wrap Crypto.Kzg.ComputeCells.RISCV64.liftPoly from Proofs.KzgComputeCells.RISCVFrame
open Crypto.Kzg.ComputeCells.RISCV64 (wrap liftPoly)

variable {base p : Address} {s u t : CPU} {tick : Nat} {es : Trace}
  {a b : Call base}

theorem inner {sh : Bool} {env : Environment base u} {m n : Machine}
    (run : Native env tick m s sh es n t)
    (h : Holds env.schedule p) (off : Unwritten p es) : t.mem.cells p = s.mem.cells p := by
  unfold Native at run
  split at run
  · exact sail_keeps run liftPoly h off
  · exact fft_keeps run.1 h off

theorem frame_eq {env : Environment base a.cpu} (run : Verified a env es t)
    (h : Holds env.schedule p) (free : ¬(scope base a.cpu).exclusive p) :
    t.mem.cells p = a.cpu.mem.cells p := by
  have off : Unwritten p es :=
    fun item hit access member bad => free ((run.accesses item hit access member).2.1 p bad)
  obtain ⟨_,_,_,_,_,_,_,_,_,l,r,rfl,first,one,mid,two,last,_⟩ := run.execution
  unfold joined at off
  exact (sail_keeps last wrap h off.right).trans
      ((inner two h off.left.right).trans
      ((sail_keeps mid wrap h off.left.left.right).trans
      ((inner one h off.left.left.left.right).trans
      (sail_keeps first wrap h off.left.left.left.left))))

#print axioms inner
#print axioms frame_eq
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Cosets
