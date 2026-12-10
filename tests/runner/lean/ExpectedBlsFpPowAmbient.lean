import Proofs.BlsFpPowStandardEqual

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fp)

private theorem referenceCanonical (input exponent : FieldElement) :
    ofLE (Crypto.BlsFpPow.reference input exponent) < modulus := by
  unfold Crypto.BlsFpPow.reference
  rw [ofLE_toLE, Nat.mod_eq_of_lt]
  · exact (Fp.powNat (toFp (ofLE input)) (Crypto.BlsFpPow.exponentValue exponent)).lt
  · exact (Fp.powNat (toFp (ofLE input)) (Crypto.BlsFpPow.exponentValue exponent)).lt.trans
      (by decide : modulus < 256 ^ 48)

namespace Crypto.BlsFpPow.ARM64.Standard.Ambient

example : Crypto.Baseline.Stateless.Equal bls_fp_pow.requirements :=
  bls_fp_pow.equal

example {base} (c : Call base) (out : Arm64.State) (h : CallResult c out) :
    out.readReg64 .x0 = 0#64 ∧
    resultBytes c.cpu out = toLE 48
      (fromFp (Fp.powNat (toFp (ofLE (inputBytes c.cpu))) (ofLE (encoded c.exponentWords)))) ∧
    ofLE (resultBytes c.cpu out) < modulus := by
  exact ⟨h.status, h.value, h.value ▸ referenceCanonical _ _⟩

example {base} (c : Call base) (env : c.Environment)
    (trace : List (Crypto.ARM64.Imported.InstructionObservation)) (out : Arm64.State)
    (checked : (specification).scheduled c env trace out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu trace out := checked.1

example {base} (c : Call base) : (Crypto.BlsFpPow.ARM64.fullStack c.cpu).bytes = 944 := rfl

example : Crypto.BlsFpPow.ARM64.callerStack = 912 := rfl

example {base} (c : Call base) : specification.stepBound c = 230000 := rfl

example {base} (c : Call base) (out : Arm64.State) (h : CallResult c out) :
    out.pc = c.cpu.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.returns, h.abi, h.frame⟩

end Crypto.BlsFpPow.ARM64.Standard.Ambient

namespace Crypto.BlsFpPow.RISCV64.Standard.Ambient

example : Crypto.Baseline.Stateless.Equal bls_fp_pow.requirements :=
  bls_fp_pow.equal

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : CallResult c out) :
    out.reg 10#5 = 0#64 ∧
    resultBytes c.cpu out = toLE 48
      (fromFp (Fp.powNat (toFp (ofLE (inputBytes c.cpu))) (ofLE (encoded c.exponentWords)))) ∧
    ofLE (resultBytes c.cpu out) < modulus := by
  exact ⟨h.status, h.output, h.output ▸ referenceCanonical _ _⟩

example {base} (c : Call base) (env : c.Environment)
    (trace : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (checked : (specification).scheduled c env trace out) :
    ∃ final, SailPath env.schedule 0 env.machine c.cpu trace final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := checked.1

example {base} (c : Call base) : (fullStack c.cpu).bytes = 1008 := rfl

example {base} (c : Call base) : (fullStack c.cpu).bytes - (childStack c.cpu).bytes = 928 := rfl

example {base} (c : Call base) : specification.stepBound c = 500000 := rfl

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : CallResult c out) :
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    (∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.pc, h.stack, h.saved, h.platform, h.frame⟩

end Crypto.BlsFpPow.RISCV64.Standard.Ambient

namespace Crypto.BlsFpPow.X86_64.Standard.Ambient

example : Crypto.Baseline.Stateless.Equal Baseline.bls_fp_pow.requirements :=
  Baseline.bls_fp_pow.equal

example : Crypto.Baseline.Stateless.Equal Accelerated.bls_fp_pow.requirements :=
  Accelerated.bls_fp_pow.equal

example {accelerated : Bool} {base} (c : Call accelerated base) (out : X86.Cpu) (h : CallResult c out) :
    out.regs.get .rax = 0#64 ∧
    resultBytes c.cpu out = toLE 48
      (fromFp (Fp.powNat (toFp (ofLE (inputBytes c.cpu))) (ofLE (bytes c.exponentWords)))) ∧
    ofLE (resultBytes c.cpu out) < modulus := by
  exact ⟨h.status, h.value, h.value ▸ referenceCanonical _ _⟩

example {accelerated : Bool} {base} (c : Call accelerated base) (env : c.Environment)
    (trace : List (Crypto.X86_64.Event)) (out : X86.Cpu)
    (checked : (specification accelerated).scheduled c env trace out) :
    LinkedSchedule accelerated base c.authority env 0 c.cpu trace out := checked.1

example {accelerated : Bool} {base} (c : Call accelerated base) : (frame c.cpu).bytes + (returnArea c.cpu).bytes = 944 := rfl

example {accelerated : Bool} {base} (c : Call accelerated base) :
    (wrapperFrame c.cpu).bytes + (returnArea c.cpu).bytes = 880 := rfl

example {accelerated : Bool} {base} (c : Call accelerated base) (out : X86.Cpu)
    (h : CallResult c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
      c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    ∀ p, (scope accelerated base c.cpu).protected p → ¬(scope accelerated base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  ⟨h.pc, h.stack, h.saves, h.platform, h.frame⟩

example {base} (c : Call false base) : (specification false).stepBound c = 500000 := rfl

example {base} (c : Call true base) : (specification true).stepBound c = 500000 := rfl

end Crypto.BlsFpPow.X86_64.Standard.Ambient
