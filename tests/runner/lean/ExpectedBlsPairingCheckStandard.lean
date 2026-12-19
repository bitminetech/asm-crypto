import Proofs.BlsPairingCheckEqual
import Reference.BlsPairingCheck

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

open Crypto.Baseline
open Crypto.BlsMillerLoop (Unchanged)
open EthLib.Cryptography.Bls (pairingCheck)

namespace Crypto.BlsPairingCheck

example (xs : List Pair) :
    reference xs = EthLib.Cryptography.Bls.pairingCheck (xs.map fun x =>
      (BlsG1Affine.decode x.p,BlsG2Affine.decode x.q)).toArray := rfl

namespace ARM64
section

example : Stateless.Equal specification.requirements := bls_pairing_check.equal

example {base} (c : Call base) :
    (buffers c.cpu).input = ⟨c.cpu.readReg64 .x0,8+432*c.xs.length⟩ ∧
    (buffers c.cpu).output = ⟨c.cpu.readReg64 .x2,8⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.readReg64 .x1,4608⟩ ∧
    (memory c.cpu).read64 (c.cpu.readReg64 .x0) = BitVec.ofNat 64 c.xs.length ∧
    Input (buffers c.cpu) (memory c.cpu) c.xs ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 3856 ∧ 3856 ≤ (c.cpu.sp).toNat := by
  have input := c.input.data.input
  refine ⟨?_,rfl,rfl,?_,input,c.entry.access.frame,rfl,c.entry.fits⟩
  · rw [input.count];rfl
  · rw [input.count];exact input.header

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.Kzg.FrPow.ARM64.FramedSchedule (programAt base) env Crypto.Kzg.FrPow.ARM64.modelStep
      (Crypto.Kzg.FrPow.ARM64.modelEnvironment env) 0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c : Call base) :
    specification.stepBound c =
      13 + (43 + (6 + (26796852 * (buffers c.cpu).count + 12915161) + 392 + 3)) + 7 := by
  have row : rowBound = 26796852 := by decide +kernel
  have last : finalBound = 12915161 := by decide +kernel
  rw [← row, ← last]
  rfl

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out.cpu ∧ out.fpcr = c.fpcr :=
  ⟨h.returned,h.live,h.abi,h.fpcr⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.mem.read64 (c.cpu.readReg64 .x2) = (if pairingCheck (c.xs.map Pair.decode).toArray then 1 else 0) ∧
    Input (buffers c.cpu) out.cpu.mem c.xs ∧
    Unchanged (memory c.cpu) out.cpu.mem (buffers c.cpu).input ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      out.cpu.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.value,h.published.inputs,h.published.preserved,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end ARM64

namespace RISCV64
section

example : Stateless.Equal specification.requirements := bls_pairing_check.equal

example {base} (c : Call base) :
    (buffers c.cpu).input = ⟨c.cpu.reg 10,8+432*c.xs.length⟩ ∧
    (buffers c.cpu).output = ⟨c.cpu.reg 12,8⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.reg 11,4608⟩ ∧
    (memory c.cpu).read64 (c.cpu.reg 10) = BitVec.ofNat 64 c.xs.length ∧
    Input (buffers c.cpu) (memory c.cpu) c.xs ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 3952 ∧ 3952 ≤ (c.cpu.reg 2).toNat := by
  have input := c.input.data.input
  refine ⟨?_,rfl,rfl,?_,input,c.entry.access.frame,rfl,c.entry.fits⟩
  · rw [input.count];rfl
  · rw [input.count];exact input.header

example {base} (c : Call base) (env : c.Environment) (log : Trace) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ last, SailPath env.schedule 0 env.machine c.cpu log last out ∧
      Crypto.RISCV64.SailPort.StateAgrees last out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine last := run

example {base} (c : Call base) :
    specification.stepBound c =
      20 + (307 + (6 + (65359268 * (buffers c.cpu).count + 33713204) + 392 + 3)) + 15 := by
  have row : rowBound = 65359268 := by decide +kernel
  have last : finalBound = 33713204 := by decide +kernel
  rw [← row, ← last]
  rfl

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    (out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4) :=
  ⟨h.returned,h.top,h.saved,h.platform⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.mem.read64 (c.cpu.reg 12) = (if pairingCheck (c.xs.map Pair.decode).toArray then 1 else 0) ∧
    Input (buffers c.cpu) out.mem c.xs ∧
    Unchanged (memory c.cpu) out.mem (buffers c.cpu).input ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      out.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.value,h.published.inputs,h.published.preserved,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end RISCV64

namespace X86_64
section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩

example : Stateless.Equal specification.requirements := bls_pairing_check.equal

example {base} (c : Call base) :
    (buffers c.cpu).input = ⟨c.cpu.regs.get .rdi,8+432*c.xs.length⟩ ∧
    (buffers c.cpu).output = ⟨c.cpu.regs.get .rdx,8⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.regs.get .rsi,4608⟩ ∧
    (memory c.cpu).read64 (c.cpu.regs.get .rdi) = BitVec.ofNat 64 c.xs.length ∧
    Input (buffers c.cpu) (memory c.cpu) c.xs ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 3688 ∧ 3688 ≤ (c.cpu.regs.get .rsp).toNat := by
  have input := c.input.data.input
  refine ⟨?_,rfl,rfl,?_,input,c.entry.access.frame,rfl,c.entry.fits⟩
  · rw [input.count];rfl
  · rw [input.count];exact input.header

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    ScheduledPath c.cpu c.auth env 0 c.cpu log out := run

example {base} (c : Call base) :
    specification.stepBound c =
      13 + (148 + (6 + (43832657 * (buffers c.cpu).count + 21137883) + 392 + 3)) + 8 := by
  have row : rowBound = 43832657 := by decide +kernel
  have last : finalBound = 21137883 := by decide +kernel
  rw [← row, ← last]
  rfl

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  ⟨h.returned,h.live,h.top,h.saved,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (Crypto.X86_64.byteView out.mem).read64 (c.cpu.regs.get .rdx) = (if pairingCheck (c.xs.map Pair.decode).toArray then 1 else 0) ∧
    Input (buffers c.cpu) (Crypto.X86_64.byteView out.mem) c.xs ∧
    Unchanged (memory c.cpu) (Crypto.X86_64.byteView out.mem) (buffers c.cpu).input ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      (Crypto.X86_64.byteView out.mem).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.value,h.published.inputs,h.published.preserved,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end X86_64

namespace X86_64
section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨true⟩

example : Stateless.Equal specification.requirements := ADX.bls_pairing_check.equal

example {base} (c : Call base) :
    (buffers c.cpu).input = ⟨c.cpu.regs.get .rdi,8+432*c.xs.length⟩ ∧
    (buffers c.cpu).output = ⟨c.cpu.regs.get .rdx,8⟩ ∧
    (buffers c.cpu).scratch = ⟨c.cpu.regs.get .rsi,4608⟩ ∧
    (memory c.cpu).read64 (c.cpu.regs.get .rdi) = BitVec.ofNat 64 c.xs.length ∧
    Input (buffers c.cpu) (memory c.cpu) c.xs ∧
    Frame (buffers c.cpu) (stack c.cpu).full ∧
    (stack c.cpu).size = 3688 ∧ 3688 ≤ (c.cpu.regs.get .rsp).toNat := by
  have input := c.input.data.input
  refine ⟨?_,rfl,rfl,?_,input,c.entry.access.frame,rfl,c.entry.fits⟩
  · rw [input.count];rfl
  · rw [input.count];exact input.header

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    ScheduledPath c.cpu c.auth env 0 c.cpu log out := run

example {base} (c : Call base) :
    specification.stepBound c =
      13 + (148 + (6 + (31564715 * (buffers c.cpu).count + 15986817) + 392 + 3)) + 8 := by
  have row : rowBound = 31564715 := by decide +kernel
  have last : finalBound = 15986817 := by decide +kernel
  rw [← row, ← last]
  rfl

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  ⟨h.returned,h.live,h.top,h.saved,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (Crypto.X86_64.byteView out.mem).read64 (c.cpu.regs.get .rdx) = (if pairingCheck (c.xs.map Pair.decode).toArray then 1 else 0) ∧
    Input (buffers c.cpu) (Crypto.X86_64.byteView out.mem) c.xs ∧
    Unchanged (memory c.cpu) (Crypto.X86_64.byteView out.mem) (buffers c.cpu).input ∧
    (∀ p, c.sc.protected p → ¬written (buffers c.cpu) (stack c.cpu).full p →
      (Crypto.X86_64.byteView out.mem).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.value,h.published.inputs,h.published.preserved,h.published.frame⟩

example {base} (c d : Call base) :
    specification.samePublic c d ↔ SamePublic c.cpu d.cpu ∧ c.xs = d.xs := Iff.rfl

end
end X86_64

end Crypto.BlsPairingCheck
