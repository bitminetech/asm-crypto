import Proofs.KzgCellIndices

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Crypto.KzgCellIndices

open Crypto.Baseline
open Crypto.Reference.KzgCellIndices

example : Stateless.Equal ARM64.specification.requirements := ARM64.kzg_check_cell_indices.equal
example : Stateless.Equal X86_64.specification.requirements := X86_64.kzg_check_cell_indices.equal
example : Stateless.Equal RISCV64.sailTransfer.specification.requirements :=
  RISCV64.kzg_check_cell_indices.equal

example (indices : List IndexBytes) :
    (check indices).number = (if (indices.map indexValue).toArray.any
      (· ≥ EthLib.Cryptography.Kzg.Constants.CELLS_PER_EXT_BLOB) then 16 else 0) :=
  check_number_upstream indices

namespace ARM64

open Crypto.ARM64.Imported

example {base : Address} (c : Invocation base) (fpcr : BitVec 32) :
    let n := (c.cpu.mem.read64 (c.cpu.readReg64 .x1)).toNat
    publicInput c.cpu = inputs c.cpu.mem.read64 (c.cpu.readReg64 .x0) n ∧
    specification.stepBound (c, fpcr) = 5 * n + 4 := ⟨rfl, rfl⟩

example {base : Address} (c : Invocation base) (fpcr : BitVec 32)
    (out : Crypto.ARM64.CallFrame.State) (h : specification.result (c, fpcr) out) :
    out.cpu.readReg64 .x0 = BitVec.ofNat 64 (upstreamStatus (publicInput c.cpu)) ∧
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.sp = c.cpu.sp ∧
    out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.cpu.vregs = c.cpu.vregs ∧
    out.cpu.fpsr = c.cpu.fpsr ∧ out.cpu.tpidrEl0 = c.cpu.tpidrEl0 ∧ out.fpcr = fpcr :=
  ⟨h.1.value, h.1.returns, h.1.stack, h.1.registers.regs _ (by decide),
    h.1.registers.vectors, h.1.registers.fpsr, h.1.registers.threadPointer, h.2⟩

end ARM64

namespace RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree readGpr)

example {base : Addr} (c : Invocation base) (out : CPU) (final : Machine)
    (h : sailTransfer.specification.result c (out, final)) :
    let n := (c.cpu.mem.read64 (c.cpu.reg 11#5)).toNat
    publicInput c.cpu = inputs c.cpu.mem.read64 (c.cpu.reg 10#5) n ∧
    sailTransfer.specification.stepBound c = 5 * n + 5 ∧
    out.reg 10#5 = BitVec.ofNat 64 (upstreamStatus (publicInput c.cpu)) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 :=
  ⟨rfl, rfl, h.value, h.returns, h.saved _ (by decide)⟩

example {base : Addr} {c : Invocation base} (env : SailEnvironment c)
    (events : List sailTransfer.specification.Event) (out : CPU) (final : Machine)
    (run : sailTransfer.specification.scheduled c env events (out, final))
    (result : Result c out) :
    StateAgrees final out ∧ SystemRegistersAgree env.machine final ∧
      readGpr final 3#5 = readGpr env.machine 3#5 ∧ readGpr final 4#5 = readGpr env.machine 4#5 := by
  have state := run.2.2.1
  refine ⟨state, run.2.2.2, ?_, ?_⟩
  · rw [state.regs.gprs, env.initial.regs.gprs, result.saved _ (by decide)]
  · rw [state.regs.gprs, env.initial.regs.gprs, result.saved _ (by decide)]

end RISCV64

namespace X86_64

open X86

-- The caller may grant write and execute permission at the same address.
example {base : Val} (c : Invocation base) (writable : Val → Prop) :
    ∃ changed : Invocation base,
      changed.cpu = c.cpu ∧ changed.authority.writable = writable ∧
      changed.authority.executable = c.authority.executable :=
  ⟨{ c with authority := { c.authority with writable } }, rfl, rfl, rfl⟩

example {base : Val} (c : Invocation base) :
    let n := (c.cpu.mem.readSize .q (c.cpu.regs.get .rsi)).toNat
    publicInput c.cpu = inputs (c.cpu.mem.readSize .q) (c.cpu.regs.get .rdi) n ∧
    specification.stepBound c = 5 * n + 5 := ⟨rfl, rfl⟩

example {base : Val} (c : Invocation base) (out : Cpu) (h : Result c out) :
    out.regs.get .rax = BitVec.ofNat 64 (upstreamStatus (publicInput c.cpu)) ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    ∀ p, (scope base c.cpu).protected p → out.mem.read p = c.cpu.mem.read p :=
  ⟨h.value, h.returns, h.stack, h.frame⟩

end X86_64

end Crypto.KzgCellIndices
