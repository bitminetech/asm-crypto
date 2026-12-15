import Proofs.BlsSkToPkEqual
import Proofs.BlsSkToPk.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.BlsSkToPk
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls.Signatures (SecretKey skToPk)

example (k : Vector UInt8 32) :
    reference k = (SecretKey.fromBytes (packBytes k)).toOption.map skToPk := rfl

example (k : Vector UInt8 32) :
    status k = if (SecretKey.fromBytes (packBytes k)).toOption.isSome then 0#64 else 4#64 := by
  rw [status,reference,Option.isSome_map]
  rfl

namespace Crypto.BlsSkToPk.ARM64

example : Crypto.Baseline.Stateless.Equal bls_sk_to_pk.requirements := bls_sk_to_pk.equal
example : instructionBound = 4393980 := by decide +kernel
example {base} (c : Call base) :
    (input c.cpu).bytes = 32 ∧ (output c.cpu).bytes = 48 ∧ (layoutAt c.cpu).area.bytes = 2368 :=
  ⟨rfl,rfl,rfl⟩


open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = status (key c.cpu) ∧
    (∀ bytes, reference (key c.cpu) = some bytes →
      (Crypto.BlsFpNeg.ARM64.readWords out.mem (output c.cpu).base).bytes = bytes) ∧
    (status (key c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,h.value,h.failure,h.pc,h.stackRestored⟩

end Crypto.BlsSkToPk.ARM64

namespace Crypto.BlsSkToPk.X86_64

example : Crypto.Baseline.Stateless.Equal bls_sk_to_pk.requirements := bls_sk_to_pk.equal
example : instructionBound = 6046901 := by decide +kernel
example {base} (c : Caller base) :
    (input c.cpu).bytes = 32 ∧ (output c.cpu).bytes = 48 ∧ (layoutAt c.cpu).area.bytes = 2264 :=
  ⟨rfl,rfl,rfl⟩


open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    LinkedSchedule (family base (index base c.cpu)) c.outer env 0 c.cpu es out ∧
    ∃ serial, LinkedReplay (family base (index base c.cpu)) (authority base c.cpu c.outer)
      c.cpu es serial ∧ ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = status (key c.cpu) ∧ Post c.cpu out.mem ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ platformState out = platformState c.cpu :=
  ⟨h.functional.status,h.functional.post,h.functional.pc,h.functional.stack,h.platform⟩

end Crypto.BlsSkToPk.X86_64

namespace Crypto.BlsSkToPk.X86_64.ADX

example : Crypto.Baseline.Stateless.Equal bls_sk_to_pk.requirements := bls_sk_to_pk.equal
example : instructionBound = 4335503 := by decide +kernel
example {base} (c : Caller base) :
    (input c.cpu).bytes = 32 ∧ (output c.cpu).bytes = 48 ∧ (layoutAt c.cpu).area.bytes = 2264 :=
  ⟨rfl,rfl,rfl⟩


open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    LinkedSchedule (family base (index base c.cpu)) c.outer env 0 c.cpu es out ∧
    ∃ serial, LinkedReplay (family base (index base c.cpu)) (authority base c.cpu c.outer)
      c.cpu es serial ∧ ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = status (key c.cpu) ∧ Post c.cpu out.mem ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ platformState out = platformState c.cpu :=
  ⟨h.functional.status,h.functional.post,h.functional.pc,h.functional.stack,h.platform⟩

end Crypto.BlsSkToPk.X86_64.ADX

namespace Crypto.BlsSkToPk.RISCV64

example : Crypto.Baseline.Stateless.Equal bls_sk_to_pk.requirements := bls_sk_to_pk.equal
example : instructionBound = 8556994 := by decide +kernel
example {base} (c : Call base) :
    (input c.cpu).bytes = 32 ∧ (output c.cpu).bytes = 48 ∧ (layoutAt c.cpu).area.bytes = 2480 :=
  ⟨rfl,rfl,rfl⟩


open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ a b m t n, (SailRun env.schedule 0 env.machine c.cpu a m t ∨
    ∃ j u x y, SailRun env.schedule 0 env.machine c.cpu x j u ∧
      Compression c.entry env.schedule x.length j u y m t ∧ a = x ++ y) ∧
    SailRun env.schedule a.length m t b n out ∧ StateAgrees n out ∧
    SystemRegistersAgree env.machine n ∧ es = a ++ b := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = status (key c.cpu) ∧ Value c.cpu out ∧
    (status (key c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 :=
  ⟨h.status,h.value,h.failure,h.pc,h.stack⟩

end Crypto.BlsSkToPk.RISCV64
