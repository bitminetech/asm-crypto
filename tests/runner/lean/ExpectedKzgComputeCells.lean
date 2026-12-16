import Proofs.KzgComputeCellsEqual
import Proofs.KzgComputeCells.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 500000

open Crypto.Kzg.ComputeCells
open EthLib.Cryptography.Kzg (Blob computeCells)

example (size : Nat) (blob : Blob) :
    reference size blob = if size < 2097152 then ((1 : BitVec 64), none)
      else match computeCells blob with
           | .error _ => ((10 : BitVec 64), none)
           | .ok cells => ((0 : BitVec 64), some cells) := by
  unfold reference required
  split
  · rfl
  · cases computeCells blob <;> rfl

namespace Crypto.Kzg.ComputeCells.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells.requirements) := kzg_compute_cells.equal
example : stepBound = 205674635 := by decide +kernel

example (s : Arm64.State) : (frame s).bytes = 576 := rfl

example {base size} (s out : Arm64.State) (c : Invocation base s size) (r : Result c out) :
    reference size (inputBlob s) = (out.readReg64 .x0, if out.readReg64 .x0 = 0 then
      some (Crypto.Kzg.ExtendedCells.readCells (buffers s size).output out.mem) else none) ∧
    (2097152 ≤ size → out.readReg64 .x0 ≠ 1) ∧
    (out.readReg64 .x0 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.exactResult, r.sufficient, r.failure, r.returns⟩

end Crypto.Kzg.ComputeCells.ARM64

namespace Crypto.Kzg.ComputeCells.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells.requirements .baseline) := kzg_compute_cells.equal .baseline
example : stepBound .baseline = 259379004 := by decide +kernel
example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells.requirements .sha) := kzg_compute_cells.equal .sha
example : stepBound .sha = 259379004 := by decide +kernel

example (s : X86.Cpu) : (frame s).bytes + 8 = 480 := rfl

example {profile base size} (s out : X86.Cpu) (c : Invocation profile base s size) (r : Result c out) :
    reference size (inputBlob s) = (out.regs.get .rax, if out.regs.get .rax = 0 then
      some (Crypto.Kzg.ExtendedCells.readCells (buffers s size).output (Crypto.X86_64.byteView out.mem)) else none) ∧
    (2097152 ≤ size → out.regs.get .rax ≠ 1) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.read p = s.mem.read p) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

end Crypto.Kzg.ComputeCells.X86_64

namespace Crypto.Kzg.ComputeCells.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells.requirements) := kzg_compute_cells.equal
example : stepBound = 386625967 := by decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 736 := rfl

example {base size} (s out : Crypto.RISCV64.CPU) (c : Invocation base s size) (r : Result c out) :
    reference size (inputBlob s) = (out.reg 10#5, if out.reg 10#5 = 0 then
      some (Crypto.Kzg.ExtendedCells.readCells (buffers s size).output out.mem) else none) ∧
    (2097152 ≤ size → out.reg 10#5 ≠ 1) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

open Crypto.RISCV64.SailPort
example {base} (c : Call base) (env : Environment base c.cpu c.size) (events : Trace)
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env events out) :
    ∃ es f m n u, events = es ++ f ∧ History c.ready env es m u ∧
      SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧
      SystemRegistersAgree env.machine n := h

end Crypto.Kzg.ComputeCells.RISCV64
