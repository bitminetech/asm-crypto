import Proofs.HMACSHA256.RISCV64FinishEqual

/-! Independent RV64 contract checks for the externally pinned HMAC finishing
helper. The other target profiles are checked separately. -/

namespace Crypto.HMACSHA256.RISCV64.hmac_finish

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (memoryBytes32)

example : Stateless.Equal narrowRequirements := narrow_equal

example {base} (c : FinishSailInvocation base) (i : Fin c.input.bytes.size) (j : Fin 64) :
    c.state.mem.read64 (c.state.reg 10#5) = BitVec.ofNat 64 c.input.size ∧
    c.state.mem.read64 (c.state.reg 10#5 + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.mem.read64 (c.state.reg 10#5 + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.mem.read8 (c.state.reg 10#5 + BitVec.ofNat 64 (c.input.offset + i.val)) =
      c.input.bytes[i.val]!.toBitVec ∧
    c.state.mem.read8 (c.state.reg 11#5 + BitVec.ofNat 64 j.val) = c.key[j.val].toBitVec ∧
    c.input.size ≤ c.extent ∧ c.input.bytes.size < 2^61 :=
  ⟨c.caller.encoded.size, c.caller.encoded.offset, c.caller.encoded.count, c.caller.encoded.bytes i,
    c.caller.keyAt j, c.caller.accessible, c.caller.lengthBound⟩

example {base} (c : FinishSailInvocation base) :
    ∃ out machine trace, c.Execution (finishSerialEnvironment c) 0 out machine trace ∧
      out.pc = c.state.reg 1#5 ∧ out.reg 2#5 = c.state.reg 2#5 ∧ out.reg 10#5 = 0#64 ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.state.reg r) ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.state.reg (frameSlot i.val).register) ∧
      StateAgrees machine out ∧ SystemRegistersAgree c.machine machine ∧
      memoryBytes32 out.mem (c.state.reg 12#5) =
        (EthLib.Cryptography.Hash.Sha256.hash32
          (EthLib.Cryptography.Hash.Hmac.xorPad (EthLib.Base.packBytes c.key) EthLib.Cryptography.Hash.Hmac.OPAD ++
            EthLib.Cryptography.Hash.Sha256.hash c.input.bytes)).map UInt8.toBitVec ∧
      trace.length ≤ 75 + callSteps c.input.bytes.size + callSteps 96 ∧
      (∀ p, ¬ (⟨c.state.reg 2#5 - 720#64, 720⟩ : Region).Contains p →
         ¬ (⟨c.state.reg 12#5, 32⟩ : Region).Contains p → out.mem.cells p = c.state.mem.cells p) := by
  obtain ⟨out, machine, trace, steps, result, budget, frame⟩ := narrow_equal.referenceAndSafety c
  exact ⟨out, machine, trace, steps, result.1.returnPC, result.1.stack, result.1.status,
    result.1.pointers, result.1.saved, result.2.1, result.2.2, result.1.bytes, budget, frame⟩

example {base} (c d : FinishSailInvocation base) (same : FinishSailSamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD finalC finalD trace,
      c.Execution envC tickC outC finalC trace ∧ d.Execution envD tickD outD finalD trace ∧
      c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc :=
  narrow_equal.publicControlAndAddresses c d same envC envD tickC tickD

example {base} (c : FinishSailInvocation base) :
    ∃ steps : Nat, steps ≤ 75 + callSteps c.input.bytes.size + callSteps 96 ∧
      ∀ (d : FinishSailInvocation base) (_ : FinishSailSamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps :=
  narrow_equal.instructionTiming.2 c

#print axioms narrow_equal

end Crypto.HMACSHA256.RISCV64.hmac_finish
