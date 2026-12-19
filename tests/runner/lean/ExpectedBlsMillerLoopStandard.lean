import Proofs.BlsMillerLoopEqual
import Reference.BlsMillerLoop

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 8000000

open Crypto.Baseline
open EthLib.Cryptography.Bls (millerLoop blsX Fp12)

namespace Crypto.BlsMillerLoop

example : reference [] = Fp12.one := by rw [reference]

example (x : Pair) (xs : List Pair) :
    reference (x :: xs) = EthLib.Cryptography.Bls.millerLoop blsX x.q.decode x.p.decode * reference xs := by
  rw [reference];rfl

namespace ARM64
section

example : Stateless.Equal specification.requirements := bls_miller_loop.equal

example {base} (c : Call base) :
    (buffers c.cpu).output = ⟨c.cpu.readReg64 .x0,576⟩ ∧
    (buffers c.cpu).entries = ⟨c.cpu.readReg64 .x1,576*(c.cpu.readReg64 .x2).toNat⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.readReg64 .x3,1056⟩ ∧
    0 < (c.cpu.readReg64 .x2).toNat ∧ c.xs.length = (c.cpu.readReg64 .x2).toNat ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 2912 ∧ 2912 ≤ (c.cpu.sp).toNat :=
  ⟨rfl,rfl,rfl,c.entry.access.frame.buffers.nonempty,c.input.count,c.entry.access.frame,rfl,c.entry.fits⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.Kzg.FrPow.ARM64.FramedSchedule (programAt base) env Crypto.Kzg.FrPow.ARM64.modelStep
      (Crypto.Kzg.FrPow.ARM64.modelEnvironment env) 0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c : Call base) :
    specification.stepBound c =
      13 + ((buffers c.cpu).count * 42 + 43 + 3 + 63 * (2 + 19790 + 0 + (2 + (buffers c.cpu).count * 37463) + (2 + (2 + (buffers c.cpu).count * 61943) + 1) + 3)) + 7 := by
  have sq : squareCost = 19790 := by decide +kernel
  have dbl : rowCost false = 37463 := by decide +kernel
  have add : rowCost true = 61943 := by decide +kernel
  rw [← sq, ← dbl, ← add]
  rfl

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out.cpu ∧ out.fpcr = c.fpcr :=
  ⟨h.returned,h.live,h.abi,h.fpcr⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    BlsFp12Mul.values out.cpu.mem (c.cpu.readReg64 .x0) = BlsFp12Mul.fromFp12 (reference c.xs) ∧
    Holds (buffers c.cpu) out.cpu.mem (evaluate c.xs) ∧ Pairs out.cpu.mem (c.cpu.readReg64 .x1) c.xs ∧
    (∀ i, i < (c.cpu.readReg64 .x2).toNat → Unchanged (memory c.cpu) out.cpu.mem (source ((buffers c.cpu).row i))) ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      out.cpu.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.acc,h.published.holds,h.published.inputs,h.published.sources,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end ARM64

namespace RISCV64
section

example : Stateless.Equal specification.requirements := bls_miller_loop.equal

example {base} (c : Call base) :
    (buffers c.cpu).output = ⟨c.cpu.reg 10,576⟩ ∧
    (buffers c.cpu).entries = ⟨c.cpu.reg 11,576*(c.cpu.reg 12).toNat⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.reg 13,1056⟩ ∧
    0 < (c.cpu.reg 12).toNat ∧ c.xs.length = (c.cpu.reg 12).toNat ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 2896 ∧ 2896 ≤ (c.cpu.reg 2).toNat :=
  ⟨rfl,rfl,rfl,c.entry.access.frame.buffers.nonempty,c.input.count,c.entry.access.frame,rfl,c.entry.fits⟩

example {base} (c : Call base) (env : c.Environment) (log : Trace) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ last, SailPath env.schedule 0 env.machine c.cpu log last out ∧
      Crypto.RISCV64.SailPort.StateAgrees last out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine last := run

example {base} (c : Call base) :
    specification.stepBound c =
      20 + ((buffers c.cpu).count * 217 + 307 + 4 + 63 * (2 + 51506 + 1 + (2 + (buffers c.cpu).count * 91615) + (4 + (2 + (buffers c.cpu).count * 150521) + 1) + 3)) + 15 := by
  have sq : squareCost = 51506 := by decide +kernel
  have dbl : rowCost false = 91615 := by decide +kernel
  have add : rowCost true = 150521 := by decide +kernel
  rw [← sq, ← dbl, ← add]
  rfl

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    (out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4) :=
  ⟨h.returned,h.top,h.saved,h.platform⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    BlsFp12Mul.values out.mem (c.cpu.reg 10) = BlsFp12Mul.fromFp12 (reference c.xs) ∧
    Holds (buffers c.cpu) out.mem (evaluate c.xs) ∧ Pairs out.mem (c.cpu.reg 11) c.xs ∧
    (∀ i, i < (c.cpu.reg 12).toNat → Unchanged (memory c.cpu) out.mem (source ((buffers c.cpu).row i))) ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      out.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.acc,h.published.holds,h.published.inputs,h.published.sources,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end RISCV64

namespace X86_64
section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩

example : Stateless.Equal specification.requirements := bls_miller_loop.equal

example {base} (c : Call base) :
    (buffers c.cpu).output = ⟨c.cpu.regs.get .rdi,576⟩ ∧
    (buffers c.cpu).entries = ⟨c.cpu.regs.get .rsi,576*(c.cpu.regs.get .rdx).toNat⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.regs.get .rcx,1056⟩ ∧
    0 < (c.cpu.regs.get .rdx).toNat ∧ c.xs.length = (c.cpu.regs.get .rdx).toNat ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 2776 ∧ 2776 ≤ (c.cpu.regs.get .rsp).toNat :=
  ⟨rfl,rfl,rfl,c.entry.access.frame.buffers.nonempty,c.input.count,c.entry.access.frame,rfl,c.entry.fits⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    ScheduledPath c.cpu c.auth env 0 c.cpu log out := run

example {base} (c : Call base) :
    specification.stepBound c =
      13 + ((buffers c.cpu).count * 129 + 148 + 1 + 63 * (2 + 32286 + 0 + (2 + (buffers c.cpu).count * 60733) + (5 + (2 + (buffers c.cpu).count * 100917) + 1) + 3)) + 8 := by
  have sq : squareCost = 32286 := by decide +kernel
  have dbl : rowCost false = 60733 := by decide +kernel
  have add : rowCost true = 100917 := by decide +kernel
  rw [← sq, ← dbl, ← add]
  rfl

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  ⟨h.returned,h.live,h.top,h.saved,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    BlsFp12Mul.values (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rdi) = BlsFp12Mul.fromFp12 (reference c.xs) ∧
    Holds (buffers c.cpu) (Crypto.X86_64.byteView out.mem) (evaluate c.xs) ∧ Pairs (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rsi) c.xs ∧
    (∀ i, i < (c.cpu.regs.get .rdx).toNat → Unchanged (memory c.cpu) (Crypto.X86_64.byteView out.mem) (source ((buffers c.cpu).row i))) ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      (Crypto.X86_64.byteView out.mem).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.acc,h.published.holds,h.published.inputs,h.published.sources,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end X86_64

namespace X86_64
section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨true⟩

example : Stateless.Equal specification.requirements := ADX.bls_miller_loop.equal

example {base} (c : Call base) :
    (buffers c.cpu).output = ⟨c.cpu.regs.get .rdi,576⟩ ∧
    (buffers c.cpu).entries = ⟨c.cpu.regs.get .rsi,576*(c.cpu.regs.get .rdx).toNat⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.regs.get .rcx,1056⟩ ∧
    0 < (c.cpu.regs.get .rdx).toNat ∧ c.xs.length = (c.cpu.regs.get .rdx).toNat ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 2776 ∧ 2776 ≤ (c.cpu.regs.get .rsp).toNat :=
  ⟨rfl,rfl,rfl,c.entry.access.frame.buffers.nonempty,c.input.count,c.entry.access.frame,rfl,c.entry.fits⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    ScheduledPath c.cpu c.auth env 0 c.cpu log out := run

example {base} (c : Call base) :
    specification.stepBound c =
      13 + ((buffers c.cpu).count * 129 + 148 + 1 + 63 * (2 + 24294 + 0 + (2 + (buffers c.cpu).count * 43195) + (5 + (2 + (buffers c.cpu).count * 71835) + 1) + 3)) + 8 := by
  have sq : squareCost = 24294 := by decide +kernel
  have dbl : rowCost false = 43195 := by decide +kernel
  have add : rowCost true = 71835 := by decide +kernel
  rw [← sq, ← dbl, ← add]
  rfl

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  ⟨h.returned,h.live,h.top,h.saved,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    BlsFp12Mul.values (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rdi) = BlsFp12Mul.fromFp12 (reference c.xs) ∧
    Holds (buffers c.cpu) (Crypto.X86_64.byteView out.mem) (evaluate c.xs) ∧ Pairs (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rsi) c.xs ∧
    (∀ i, i < (c.cpu.regs.get .rdx).toNat → Unchanged (memory c.cpu) (Crypto.X86_64.byteView out.mem) (source ((buffers c.cpu).row i))) ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      (Crypto.X86_64.byteView out.mem).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.acc,h.published.holds,h.published.inputs,h.published.sources,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end X86_64

end Crypto.BlsMillerLoop
