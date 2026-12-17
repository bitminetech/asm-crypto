import Proofs.KzgComputeCellsAndKzgProofsEqual
import Proofs.KzgComputeCellsAndKzgProofs.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 500000

open Crypto.Kzg.ComputeCellsAndKzgProofs
open EthLib.Cryptography.Kzg (Blob TrustedSetup computeCellsAndKzgProofs)

example (size : Nat) (st : TrustedSetup) (blob : Blob) :
    reference size st blob = if size < 2097152 then ((1 : BitVec 64), none)
      else match computeCellsAndKzgProofs st blob with
           | .error _ => ((10 : BitVec 64), none)
           | .ok cells => ((0 : BitVec 64), some cells) := by
  unfold reference required
  split
  · rfl
  · cases computeCellsAndKzgProofs st blob <;> rfl

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells_and_kzg_proofs.requirements) := kzg_compute_cells_and_kzg_proofs.equal
example : stepBound = 142341131812 := by decide +kernel

example (s : Arm64.State) : (frame s).bytes = 2560 := rfl

example {rom st base size} (s out : Arm64.State) (c : Invocation rom base s size) (r : Result st c out) :
    reference size st (blob s) = (out.readReg64 .x0, if out.readReg64 .x0 = 0 then
      some (Crypto.Kzg.ExtendedCells.readCells (buffers s size).output out.mem, Crypto.Kzg.Fk20.readProofs (buffers s size).fk.out out.mem) else none) ∧
    (2097152 ≤ size → out.readReg64 .x0 ≠ 1) ∧
    (out.readReg64 .x0 ≠ 0 → ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).out.Contains p) → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.exactResult, r.sufficient, r.failure, r.returns⟩

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells_and_kzg_proofs.requirements .baseline) := kzg_compute_cells_and_kzg_proofs.equal .baseline
example : stepBound .baseline = 314202468011 := by decide +kernel
example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells_and_kzg_proofs.requirements .sha) := kzg_compute_cells_and_kzg_proofs.equal .sha
example : stepBound .sha = 314202468011 := by decide +kernel

example (s : X86.Cpu) : (frame s).bytes + 8 = 2424 := rfl

example {rom st profile base size} (s out : X86.Cpu) (c : Invocation rom profile base s size) (r : Result st c out) :
    reference size st (blob s) = (out.regs.get .rax, if out.regs.get .rax = 0 then
      some (Crypto.Kzg.ExtendedCells.readCells (buffers s size).output (Crypto.X86_64.byteView out.mem), Crypto.Kzg.Fk20.readProofs (buffers s size).fk.out (Crypto.X86_64.byteView out.mem)) else none) ∧
    (2097152 ≤ size → out.regs.get .rax ≠ 1) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).out.Contains p) → out.mem.read p = s.mem.read p) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_cells_and_kzg_proofs.requirements) := kzg_compute_cells_and_kzg_proofs.equal
example : stepBound = 269774903137 := by decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 2704 := rfl

example {rom st base size} (s out : Crypto.RISCV64.CPU) (c : Invocation rom base s size) (r : Result st c out) :
    reference size st (blob s) = (out.reg 10#5, if out.reg 10#5 = 0 then
      some (Crypto.Kzg.ExtendedCells.readCells (buffers s size).output out.mem, Crypto.Kzg.Fk20.readProofs (buffers s size).fk.out out.mem) else none) ∧
    (2097152 ≤ size → out.reg 10#5 ≠ 1) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).out.Contains p) → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

open Crypto.RISCV64.SailPort
example {base} (c : Call base) (env : Environment c.rom base c.cpu c.size) (events : Trace)
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env events out) :
    ∃ es f m n u, events = es ++ f ∧ History c.ready env es m u ∧
      SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧
      SystemRegistersAgree env.machine n := h

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
