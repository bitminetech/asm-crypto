import Proofs.BlsKeyCacheFillEqual
import Proofs.BlsKeyCacheFill.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.BlsKeyCacheFill
open Crypto.BlsFpNeg (FieldElement)
open EthLib.Cryptography.Bls (G1)

example (k : FieldElement) (old : Entry) :
    checked k old =
    match (G1.keyValidatePoint k).toOption.map Crypto.BlsG1Uncompress.encodePoint with
    | none => ⟨2,k,old.x,old.y⟩
    | some p => ⟨1,k,p.x,p.y⟩ := rfl

example (keys : Nat → FieldElement) (first count capacity : Nat) (old : Nat → Entry) (i : Nat) :
    reference keys first count capacity old i =
      if first ≤ i ∧ i < min (first + count) capacity then
        if (old i).hit (keys i) then old i else checked (keys i) (old i)
      else old i := rfl

namespace Crypto.BlsKeyCacheFill.ARM64

example : Crypto.Baseline.Stateless.Equal bls_key_cache_fill.requirements := bls_key_cache_fill.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 2880 := rfl

example : roundBound = 8559381 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = ((request c.cpu).stop - (request c.cpu).first) * 8559381 + 29 := rfl

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = 0#64 ∧
    Filled (request c.cpu) c.cpu.mem out.mem ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,h.entries,h.pc,h.stackRestored⟩

end Crypto.BlsKeyCacheFill.ARM64

namespace Crypto.BlsKeyCacheFill.X86_64

example : Crypto.Baseline.Stateless.Equal bls_key_cache_fill.requirements := bls_key_cache_fill.equal
example {base} (c : Caller base) :
    (layoutAt c.cpu).area.bytes = 2712 := rfl

example : roundBound false = 11691684 := by decide +kernel
example : roundBound true = 8269554 := by decide +kernel
example {base} (c : Caller base) :
    specification.stepBound c = ((request c.cpu).stop - (request c.cpu).first) * (if c.adx then 8269554 else 11691684) + 28 := by
  change _ * roundBound c.adx + 28 = _
  rw [show roundBound c.adx = (if c.adx then 8269554 else 11691684) by cases c.adx <;> decide +kernel]

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    LinkedSchedule (family c.adx base) c.outer env 0 c.cpu es out ∧
    ∃ serial, LinkedReplay (family c.adx base) (authority c.adx base c.cpu c.outer)
      c.cpu es serial ∧ ∀ p, ¬(scopeAt c.adx base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
    Filled (request c.cpu) (byteView c.cpu.mem) (byteView out.mem) ∧
    Crypto.BlsG1Uncompress.X86_64.CallerABI c.cpu out ∧ platformState out = platformState c.cpu :=
  ⟨h.status,h.entries,h.abi,h.platform⟩

end Crypto.BlsKeyCacheFill.X86_64

namespace Crypto.BlsKeyCacheFill.RISCV64

example : Crypto.Baseline.Stateless.Equal bls_key_cache_fill.requirements := bls_key_cache_fill.equal
example {base} (c : Call base) :
    (layoutAt c.cpu).area.bytes = 3024 := rfl

example : roundBound = 16645771 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = ((request c.cpu).stop - (request c.cpu).first) * 16645771 + 40 := rfl

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ n, Crypto.BlsKeyValidatePoint.RISCV64.NativeRun env.schedule 0 c.machine c.cpu es n out ∧
      StateAgrees n out ∧ SystemRegistersAgree c.machine n := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = 0#64 ∧
    Filled (request c.cpu) c.cpu.mem out.mem ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.code,h.entries,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.BlsKeyCacheFill.RISCV64
