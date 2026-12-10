import Proofs.BlsG1InSubgroup.RISCVWrapperMarkers
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core run_keeps_register)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsG1Double.RISCV64 (loop testCycle)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def wrapperRetained : List Reg := [2#5,3#5,4#5,8#5,9#5,18#5,19#5,20#5,21#5,22#5,
  23#5,24#5,25#5,26#5,27#5]

def keeps (ops : List Op) (registers : List Reg) : Bool :=
  ops.all fun op => registers.all fun r => decide (op.registerTarget ≠ some r)

theorem keeps_regs {ops : List Op} {registers : List Reg} (checked : keeps ops registers = true)
    (s : CPU) (r : Reg) (held : r ∈ registers) : (runDecoded ops s).reg r = s.reg r := by
  apply run_keeps_register
  intro op found
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked op found) r held)

theorem scan_preserves {ops : List Crypto.Poly1305.RISCV64.Op} {registers : List Reg}
    (checked : keeps (ops.map .core) registers = true) (s : CPU) (r : Reg) (held : r ∈ registers)
    (n : Nat) : (loop ops n s).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (execute ops (loop ops n s)).reg r = _
    rw [← run_core]
    exact (keeps_regs checked _ r held).trans ih

theorem Probe.retains (probe : Probe) (s : CPU) (r : Reg) (held : r ∈ wrapperRetained) :
    (probe.scanned s).reg r = s.reg r := by
  have setup : keeps (probe.args.map .core) wrapperRetained = true := by cases probe <;> decide +kernel
  have scan : keeps (testCycle.map .core) wrapperRetained = true := by decide +kernel
  exact (scan_preserves scan _ r held 6).trans (by
    rw [← run_core]
    exact keeps_regs setup s r held)

theorem compare_retains (s : CPU) (r : Reg) (held : r ∈ wrapperRetained) :
    (loop compareCycle 6 (execute compareArgs s)).reg r = s.reg r := by
  have setup : keeps (compareArgs.map .core) wrapperRetained = true := by decide +kernel
  have scan : keeps (compareCycle.map .core) wrapperRetained = true := by decide +kernel
  exact (scan_preserves scan _ r held 6).trans (by
    rw [← run_core]
    exact keeps_regs setup s r held)

theorem input_marker_retains (s : CPU) (r : Reg) (held : r ∈ wrapperRetained) (other : r ≠ 19#5) :
    (runDecoded inputMarker s).reg r = s.reg r := by
  have proof : keeps inputMarker (wrapperRetained.filter (· != 19#5)) = true := by decide +kernel
  exact keeps_regs proof s r (List.mem_filter.mpr ⟨held, bne_iff_ne.mpr other⟩)

theorem product_marker_retains (s : CPU) (r : Reg) (held : r ∈ wrapperRetained) (other : r ≠ 20#5) :
    (runDecoded productMarker s).reg r = s.reg r := by
  have proof : keeps productMarker (wrapperRetained.filter (· != 20#5)) = true := by decide +kernel
  exact keeps_regs proof s r (List.mem_filter.mpr ⟨held, bne_iff_ne.mpr other⟩)

theorem compare_marker_retains (s : CPU) (r : Reg) (held : r ∈ wrapperRetained) (other : r ≠ 20#5) :
    (runDecoded compareMarker s).reg r = s.reg r := by
  have proof : keeps compareMarker (wrapperRetained.filter (· != 20#5)) = true := by decide +kernel
  exact keeps_regs proof s r (List.mem_filter.mpr ⟨held, bne_iff_ne.mpr other⟩)

#print axioms Probe.retains
#print axioms compare_retains
#print axioms input_marker_retains
#print axioms product_marker_retains
#print axioms compare_marker_retains

end Crypto.BlsG1InSubgroup.RISCV64
