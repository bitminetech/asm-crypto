import Proofs.BlsEthAggregatePubkeysEqual
import Proofs.BlsEthAggregatePubkeys.ARMFPCR

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open Crypto.BlsEthAggregatePubkeys
open Crypto.BlsAggregateKeys (Keys)
open EthLib.Cryptography.Bls.Signatures (ethAggregatePubkeys)

example (ks : Keys) : reference ks = ethAggregatePubkeys ks.toArray := rfl
example (ks : Keys) : status ks = match ethAggregatePubkeys ks.toArray with
    | .ok _ => 0#64
    | .error .emptyPubkeyList => 9#64
    | .error _ => 5#64 := by
  unfold status reference
  cases ethAggregatePubkeys ks.toArray with
  | ok p => rfl
  | error e => cases e <;> rfl

namespace Crypto.BlsEthAggregatePubkeys.ARM64

example : Crypto.Baseline.Stateless.Equal bls_eth_aggregate_pubkeys.requirements := bls_eth_aggregate_pubkeys.equal
example {base} (c : Call base) :
    (output c.cpu).bytes = 48 ∧ (layoutAt c.cpu).area.bytes = 3408 := ⟨rfl,rfl⟩

example : Crypto.BlsAggregateKeys.ARM64.roundBound = 8569071 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = (list c.cpu).length * 8569071 + 233057 := by
  change (list c.cpu).length * Crypto.BlsAggregateKeys.ARM64.roundBound + 64 +
    (1087 + Crypto.BlsG1Affine.ARM64.instructionBound) + 24 = _
  rw [Nat.add_assoc, Nat.add_assoc]
  rfl

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = status (list c.cpu) ∧
    (∀ p, reference (list c.cpu) = .ok p → (Crypto.BlsFpNeg.ARM64.readWords out.mem (output c.cpu).base).bytes = p) ∧
    (status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status,h.value,h.failure,h.pc,h.stackRestored⟩

end Crypto.BlsEthAggregatePubkeys.ARM64

namespace Crypto.BlsEthAggregatePubkeys.X86_64

example : Crypto.Baseline.Stateless.Equal bls_eth_aggregate_pubkeys.requirements := bls_eth_aggregate_pubkeys.equal
example {base} (c : Caller base) :
    (output c.cpu).bytes = 48 ∧ (layoutAt c.cpu).area.bytes = 3208 := ⟨rfl,rfl⟩

private theorem baseRounds : Crypto.BlsAggregateKeys.X86_64.roundBound false = 11704766 := by decide +kernel
private theorem adxRounds : Crypto.BlsAggregateKeys.X86_64.roundBound true = 8278640 := by decide +kernel
example {base} (c : Caller base) :
    specification.stepBound c = (list c.cpu).length * (if c.adx then 8278640 else 11704766) +
      (if c.adx then 502733 else 504065) := by
  change (list c.cpu).length * Crypto.BlsAggregateKeys.X86_64.roundBound c.adx + 139 +
    compressBound c.adx + 24 = _
  rw [Nat.add_assoc, Nat.add_assoc]
  cases c.adx
  · rw [baseRounds, show 139 + (compressBound false + 24) = 504065 by decide +kernel]
    rfl
  · rw [adxRounds, show 139 + (compressBound true + 24) = 502733 by decide +kernel]
    rfl

open X86 Crypto.X86_64 Crypto.X86_64.Linked
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    LinkedSchedule (family c.adx base (index c.adx base c.cpu)) c.outer env 0 c.cpu es out ∧
    ∃ serial, LinkedReplay (family c.adx base (index c.adx base c.cpu)) (authority c.adx base c.cpu c.outer)
      c.cpu es serial ∧ ∀ p, ¬(scopeAt c.adx base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = status (list c.cpu) ∧
    (∀ p, reference (list c.cpu) = .ok p →
      (Crypto.BlsFpMul.X86_64.readLimbs out.mem (output c.cpu).base).bytes = p) ∧
    (status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp+8#64 ∧ platformState out = platformState c.cpu :=
  ⟨h.functional.status,h.functional.post.value,h.functional.post.failure,h.functional.pc,h.functional.stack,h.platform⟩

end Crypto.BlsEthAggregatePubkeys.X86_64

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

example : Crypto.Baseline.Stateless.Equal bls_eth_aggregate_pubkeys.requirements := bls_eth_aggregate_pubkeys.equal
example {base} (c : Call base) :
    (output c.cpu).bytes = 48 ∧ (layoutAt c.cpu).area.bytes = 3520 := ⟨rfl,rfl⟩

example : Crypto.BlsAggregateKeys.RISCV64.roundBound = 16664737 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = (list c.cpu).length * 16664737 + 505688 := by
  change (list c.cpu).length * Crypto.BlsAggregateKeys.RISCV64.roundBound + 255 +
    Crypto.BlsG1Compress.RISCV64.instructionBound + 37 = _
  rw [Nat.add_assoc, Nat.add_assoc]
  rfl

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Call base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ f g t n, Walk (c.session env) (c.session env).first f t ∧
      Crypto.BlsKeyValidatePoint.RISCV64.NativeRun env.schedule t.tick t.machine t.cpu g n out ∧
      StateAgrees n out ∧ SystemRegistersAgree c.machine n ∧ es = f ++ g := run

example {base} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 = status (list c.cpu) ∧
    (∀ p, reference (list c.cpu) = .ok p → (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (output c.cpu).base).bytes = p) ∧
    (status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.code,h.value,h.failure,h.pc,h.stack,h.gp,h.tp⟩

end Crypto.BlsEthAggregatePubkeys.RISCV64
