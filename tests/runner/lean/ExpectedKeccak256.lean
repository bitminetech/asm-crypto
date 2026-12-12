import Proofs.Keccak256

open Crypto.Baseline
open Crypto.ARM64.Imported (memoryBytes32)

namespace Crypto.Keccak256.ARM64

example : Stateless.Equal keccak256.requirements := keccak256.equal

example {base} (c : Invocation base) :
    c.memory.input = ⟨c.cpu.readReg64 .x0, c.extent⟩ ∧
    c.memory.digest = ⟨c.cpu.readReg64 .x1, 32⟩ ∧
    c.memory.frame.bytes = 400 ∧
    specification.stepBound c = 8208 + 7351 * (c.message.bytes.size / 136) :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Schedule) trace out
    (run : specification.scheduled c env trace out) :
    ScheduledExecution base env 0 ⟨c.cpu, c.fpcr⟩ trace out := run.1

example {base} (c : Invocation base) (out : Crypto.ARM64.CallFrame.State) (r : specification.result c out) :
    out.cpu.readReg64 .x0 = 0 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out.cpu ∧ out.fpcr = c.fpcr ∧
    memoryBytes32 out.cpu.mem (c.cpu.readReg64 .x1) =
      (EthLib.Cryptography.Hash.Keccak.keccak256 c.message.bytes).map UInt8.toBitVec ∧
    (∀ p, c.memory.scope.protected p → ¬c.memory.frame.Contains p → ¬c.memory.digest.Contains p →
      out.cpu.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, c.memory.scope.protected p → out.cpu.mem.perm p = c.cpu.mem.perm p) :=
  ⟨r.1.status, r.1.returns, r.1.running, r.1.abi, r.2, r.1.digest, r.1.preservesBorrowed, r.1.permissions⟩

example {base} (c : Invocation base) (env : c.Schedule) profile trace out cost
    (run : specification.costed c env profile trace out cost) : out.fpcr = c.fpcr :=
  run.1.erase.preservesFPCR

example {base} (c : Invocation base) out (r : specification.result c out) :
    out.cpu.readReg64 (.gpr 18#5) = c.cpu.readReg64 (.gpr 18#5) :=
  r.1.abi.x18_to_x30 ⟨18, by decide⟩ (by decide)

end Crypto.Keccak256.ARM64

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (byteView Environment platformState savedReg)

example : Stateless.Equal keccak256.requirements := keccak256.equal

example {base} (c : Invocation base) :
    c.memory.input = ⟨c.cpu.regs.get .rdi, c.extent⟩ ∧
    c.memory.digest = ⟨c.cpu.regs.get .rsi, 32⟩ ∧
    c.memory.frame.bytes = 496 ∧
    specification.stepBound c = (callCode roundBody c.message.bytes).length :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : Environment c.memory.scope) trace out
    (run : specification.scheduled c env trace out) :
    ScheduledExecution base c.authority env 0 c.cpu trace out ∧ DataFootprint c trace := run

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    memoryBytes32 (byteView out.mem) (c.cpu.regs.get .rsi) =
      (EthLib.Cryptography.Hash.Keccak.keccak256 c.message.bytes).map UInt8.toBitVec ∧
    (∀ p, c.memory.scope.protected p → ¬c.memory.frame.Contains p → ¬c.memory.digest.Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.running, r.saved, r.platform, r.digest, r.preservesBorrowed⟩

end Crypto.Keccak256.X86_64

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)

example : Stateless.Equal keccak256.requirements := keccak256.equal

example {base} (c : Invocation base) :
    c.memory.input = ⟨c.cpu.reg 10#5, c.extent⟩ ∧
    c.memory.digest = ⟨c.cpu.reg 11#5, 32⟩ ∧
    c.memory.frame.bytes = 432 ∧
    specification.stepBound c = 2 * (callCode body c.message.bytes).length :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : Environment c) trace out
    (run : specification.scheduled c env trace out) :
    ScheduledExecution base env.schedule 0 c.cpu c.code trace out ∧
    ∃ final, SailSchedule base env.schedule 0 c.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final :=
  ⟨run.1.1, run.2⟩

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) :
    out.reg 10#5 = 0 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ reg ∈ savedRegisters, out.reg reg = c.cpu.reg reg) ∧
    memoryBytes32 out.mem (c.cpu.reg 11#5) =
      (EthLib.Cryptography.Hash.Keccak.keccak256 c.message.bytes).map UInt8.toBitVec ∧
    (∀ p, c.memory.scope.protected p → ¬c.memory.frame.Contains p → ¬c.memory.digest.Contains p →
      out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, c.memory.scope.protected p → out.mem.perm p = c.cpu.mem.perm p) :=
  ⟨r.status, r.returns, r.sp, r.abi _ (by decide), r.abi _ (by decide), r.abi, r.digest, r.preservesBorrowed, r.permissions⟩

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out)
    (suffix : Fin 2) :
    let p := base + BitVec.ofNat 64 (codeBytes + suffix.val)
    out.mem.cells p = c.cpu.mem.cells p := by
  let p := base + BitVec.ofNat 64 (codeBytes + suffix.val)
  have inside : c.memory.image.Contains p := by
    apply Crypto.ARM64.Imported.caller_region_contains_offset _ c.caller.memory.imageValid
    change 0x55a + suffix.val < 0x620
    have := suffix.isLt
    omega
  exact r.preservesBorrowed p (.inl (.inr inside))
    (fun inFrame => c.caller.memory.frameImage p ⟨inFrame, inside⟩)
    (fun inDigest => c.caller.memory.digestImage p ⟨inDigest, inside⟩)

end Crypto.Keccak256.RISCV64
