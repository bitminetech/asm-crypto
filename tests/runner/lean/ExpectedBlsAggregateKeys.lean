import Proofs.BlsAggregateKeysEqual
import Proofs.BlsAggregateKeys.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.BlsAggregateKeys
open Crypto.BlsG1Double (pointValue coordinates)
open EthLib.Cryptography.Bls (G1)
open EthLib.Cryptography.Bls.Signatures (aggregatePubkeyPoint ethAggregatePubkeys)

example (ks : Keys) : reference ks = aggregatePubkeyPoint ks.toArray := rfl
example (ks : Keys) : ethAggregatePubkeys ks.toArray =
    match reference ks with
    | .error e => .error e
    | .ok p => .ok (G1.compress p) := eth_agrees ks

example (ks : Keys) : status ks = match aggregatePubkeyPoint ks.toArray with
    | .ok _ => 0#64
    | .error .emptyPubkeyList => 9#64
    | .error _ => 5#64 := by
  unfold status reference
  cases aggregatePubkeyPoint ks.toArray with
  | ok p => rfl
  | error e => cases e <;> rfl

namespace Crypto.BlsAggregateKeys.ARM64

example : Crypto.Baseline.Stateless.Equal bls_aggregate_keys.requirements := bls_aggregate_keys.equal
example {base} (c : Call base) :
    (output c.cpu).bytes = 144 ∧ (layoutAt c.cpu).area.bytes = 3168 := ⟨rfl,rfl⟩

example : roundBound = 8569071 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = (list c.cpu).length * 8569071 + 64 := rfl

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = status (list c.cpu) ∧
    (∀ p, reference (list c.cpu) = .ok p → pointValue out.mem (output c.cpu).base = coordinates p) ∧
    (status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,h.value,h.failure,h.pc,h.stackRestored⟩

end Crypto.BlsAggregateKeys.ARM64

namespace Crypto.BlsAggregateKeys.X86_64

example : Crypto.Baseline.Stateless.Equal bls_aggregate_keys.requirements := bls_aggregate_keys.equal
example {base} (c : Caller base) :
    (output c.cpu).bytes = 144 ∧ (layoutAt c.cpu).area.bytes = 3000 := ⟨rfl,rfl⟩

private theorem baseline_bound : roundBound false = 11704766 := by decide +kernel
private theorem accelerated_bound : roundBound true = 8278640 := by decide +kernel
example {base} (c : Caller base) :
    specification.stepBound c = (list c.cpu).length * (if c.adx then 8278640 else 11704766) + 139 := by
  change (list c.cpu).length * roundBound c.adx + 139 = _
  cases c.adx
  · rw [baseline_bound];rfl
  · rw [accelerated_bound];rfl

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    LinkedSchedule (family c.adx base) c.outer env 0 c.cpu es out ∧
    ∃ serial, LinkedReplay (family c.adx base) (authority c.adx base c.cpu c.outer)
      c.cpu es serial ∧ ∀ p, ¬(scopeAt c.adx base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = status (list c.cpu) ∧
    (∀ p, reference (list c.cpu) = .ok p →
      pointValue (byteView out.mem) (output c.cpu).base = coordinates p) ∧
    (status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
    Crypto.BlsG1Uncompress.X86_64.CallerABI c.cpu out ∧ platformState out = platformState c.cpu :=
  ⟨h.status,h.value,h.failure,h.abi,h.platform⟩

end Crypto.BlsAggregateKeys.X86_64

namespace Crypto.BlsAggregateKeys.RISCV64

example : Crypto.Baseline.Stateless.Equal bls_aggregate_keys.requirements := bls_aggregate_keys.equal
example {base} (c : Call base) :
    (output c.cpu).bytes = 144 ∧ (layoutAt c.cpu).area.bytes = 3264 := ⟨rfl,rfl⟩

example : roundBound = 16664737 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = (list c.cpu).length * 16664737 + 255 := rfl

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ m, Crypto.BlsKeyValidatePoint.RISCV64.NativeRun env.schedule 0 c.machine c.cpu es m out ∧
      StateAgrees m out ∧ SystemRegistersAgree c.machine m := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = status (list c.cpu) ∧
    (∀ p, reference (list c.cpu) = .ok p → pointValue out.mem (output c.cpu).base = coordinates p) ∧
    (status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.code,h.value,h.failure,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.BlsAggregateKeys.RISCV64
