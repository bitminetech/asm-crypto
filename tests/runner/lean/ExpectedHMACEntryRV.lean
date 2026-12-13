import Proofs.HMACSHA256.RISCV64EntryEqual
import Proofs.HMACSHA256.EntryReference

namespace Crypto.HMACSHA256.RISCV64.hmac_sha256

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (memoryBytes32)

example : Stateless.Equal sailRequirements := sail_equal

example {base} (c : SailInvocation base) (i : Fin c.input.bytes.size) (j : Fin c.message.bytes.size) :
    c.state.mem.read64 (c.state.reg 10#5) = BitVec.ofNat 64 c.input.size ∧
    c.state.mem.read64 (c.state.reg 10#5 + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.mem.read64 (c.state.reg 10#5 + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.mem.read8 (c.state.reg 10#5 + BitVec.ofNat 64 (c.input.offset + i.val)) =
      c.input.bytes[i.val]!.toBitVec ∧
    c.state.mem.read64 (c.state.reg 11#5) = BitVec.ofNat 64 c.message.size ∧
    c.state.mem.read64 (c.state.reg 11#5 + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    c.state.mem.read64 (c.state.reg 11#5 + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    c.state.mem.read8 (c.state.reg 11#5 + BitVec.ofNat 64 (c.message.offset + j.val)) =
      c.message.bytes[j.val]!.toBitVec ∧
    c.input.size ≤ c.keyExtent ∧ c.message.size ≤ c.messageExtent ∧
    c.input.bytes.size < 2^61 ∧ c.message.bytes.size < 2^61 - 64 ∧
    c.state.mem.read64 (c.state.reg 12#5) = BitVec.ofNat 64 c.capacity :=
  ⟨c.caller.keyEncoded.size, c.caller.keyEncoded.offset, c.caller.keyEncoded.count, c.caller.keyEncoded.bytes i,
    c.caller.messageEncoded.size, c.caller.messageEncoded.offset, c.caller.messageEncoded.count,
    c.caller.messageEncoded.bytes j, c.caller.keyFits, c.caller.messageFits, c.caller.keyLength,
    c.caller.messageLength, c.caller.capacityAt⟩

example {base} (c : SailInvocation base) (d : SailInvocation base) (same : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD finalC finalD trace,
      c.Execution envC tickC outC finalC trace ∧ d.Execution envD tickD outD finalD trace ∧
      c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc :=
  sail_equal.publicControlAndAddresses c d same envC envD tickC tickD

example {base} (c : SailInvocation base) :
    ∃ steps : Nat, steps ≤ (if c.capacity < 96 + c.message.bytes.size then 40 else
      170 + keyStepBound c.input.bytes.size + 8 * (c.message.bytes.size / 8) + 7 * (c.message.bytes.size % 8) +
        callSteps (64 + c.message.bytes.size) + callSteps 96) ∧
      ∀ (d : SailInvocation base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps :=
  sail_equal.instructionTiming.2 c

example {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat) :
    ∃ out machine trace, c.Execution env tick out machine trace ∧
      trace.getLast? = some [.fetch (routineAddress base entry + 0x12e#64) 2] ∧
      out.reg 2#5 = c.state.reg 2#5 ∧ out.pc = c.state.reg 1#5 ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.state.reg r) ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.state.reg (frameSlot i.val).register) ∧
      StateAgrees machine out ∧ SystemRegistersAgree c.machine machine ∧
      (c.capacity < 96 + c.message.bytes.size → out.reg 10#5 = 1#64) ∧
      (96 + c.message.bytes.size ≤ c.capacity → out.reg 10#5 = 0#64 ∧
        memoryBytes32 out.mem (c.state.reg 13#5) =
          (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes).map UInt8.toBitVec) ∧
      c.Result out machine := by
  obtain ⟨out, machine, trace, run, result⟩ := sail_equal.concurrentExecution c env tick
  obtain ⟨small, full⟩ := hmacSha256_entry_reference c.input c.message c.capacity
  refine ⟨out, machine, trace, run, run.2.2.2, result.1.2.1, result.1.2.2.1, result.2.2.2,
    result.1.2.2.2.1, result.2.1, result.2.2.1, ?_, ?_, result⟩
  · intro h
    rw [result.1.1, (small h).2]
  · intro h
    refine ⟨by rw [result.1.1, (full h).2], ?_⟩
    have digest := result.1.2.2.2.2
    rw [(full h).1] at digest
    exact digest.1

#print axioms sail_equal

end Crypto.HMACSHA256.RISCV64.hmac_sha256
