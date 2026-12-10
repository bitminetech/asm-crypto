import Proofs.BlsFpInverseStandardEqual

open Crypto.BlsFpInverse
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE toLE)

example (a : Crypto.BlsFpNeg.FieldElement) :
    reference a = toLE 48 (fromFp (EthLib.Cryptography.Bls.Fp.inverse (toFp (ofLE a)))) := rfl

example (a : Crypto.BlsFpNeg.FieldElement) :
    fromFp (EthLib.Cryptography.Bls.Fp.inverse (toFp (ofLE a))) <
      EthLib.Cryptography.Bls.Fp.modulus :=
  (EthLib.Cryptography.Bls.Fp.inverse (toFp (ofLE a))).lt

set_option maxRecDepth 20000 in
example : reference (toLE 48 0) = toLE 48 0 := by decide +kernel

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpInverse.ARM64.Standard.Ambient.bls_fp_inverse.requirements :=
  Crypto.BlsFpInverse.ARM64.Standard.Ambient.bls_fp_inverse.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpInverse.RISCV64.Standard.Ambient.bls_fp_inverse.requirements :=
  Crypto.BlsFpInverse.RISCV64.Standard.Ambient.bls_fp_inverse.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpInverse.X86_64.Standard.Ambient.Baseline.bls_fp_inverse.requirements :=
  Crypto.BlsFpInverse.X86_64.Standard.Ambient.Baseline.bls_fp_inverse.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpInverse.X86_64.Standard.Ambient.Accelerated.bls_fp_inverse.requirements :=
  Crypto.BlsFpInverse.X86_64.Standard.Ambient.Accelerated.bls_fp_inverse.equal

namespace Crypto.BlsFpInverse.ARM64.Standard.Ambient

example {base} (c : Call base) : (frame c.cpu).bytes = 1040 := rfl
example {base} (c : Call base) : specification.stepBound c = 230020 := rfl

example {base} (c : Call base) (env : c.Environment)
    (trace : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

example {base} (c : Call base) (out : Arm64.State) (h : Result c out) :
    resultBytes c.cpu out = toLE 48 (fromFp (EthLib.Cryptography.Bls.Fp.inverse (toFp (ofLE (inputBytes c.cpu))))) ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧
    out.status = .Running ∧ Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.value, h.code, h.returns, h.live, h.abi,
    fun p held outside => h.frame p held (fun x => outside (.inr x)) (fun x => outside (.inl x))⟩

end Crypto.BlsFpInverse.ARM64.Standard.Ambient

namespace Crypto.BlsFpInverse.RISCV64.Standard.Ambient

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (CPU Access)

example {base} (c : Invocation base) : (frame c.cpu).bytes = 1120 := rfl
example {base} (c : Invocation base) : specification.stepBound c = 500037 := rfl

example {base} (c : Invocation base) (env : c.Environment)
    (trace : List (List Access)) (out : CPU) (run : specification.scheduled c env trace out) :
    (∃ (front middle back : List (List Access)) (mEntry mPower mReturn final : Machine)
      (afterEntry enteredChild afterChild : CPU),
      trace = front ++ (callEvents base ++ (middle ++ back)) ∧
      Crypto.BlsFpPow.RISCV64.Standard.ProductSail env.schedule 0 env.machine c.cpu front mEntry afterEntry ∧
      stepScalar.run (resumeRAM mEntry (env.schedule.advance front.length afterEntry)) =
        .ok (some linkInstruction) mPower ∧
      enteredChild = linkStep (afterEntry.write (env.schedule.advance front.length afterEntry)) ∧
      Crypto.BlsFpPow.RISCV64.Standard.SailPath env.schedule (front.length + 1)
        mPower enteredChild middle mReturn afterChild ∧
      Crypto.BlsFpPow.RISCV64.Standard.ProductSail env.schedule (front.length + 1 + middle.length)
        mReturn afterChild back final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    (∃ serial, FullPath c trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) :=
  ⟨run.1, by
    obtain ⟨serial, path⟩ := run.2
    exact ⟨serial, path, path.frame⟩⟩

example {base} (c : Invocation base) (out : CPU) (h : Result c out) :
    resultBytes c.cpu out = toLE 48 (fromFp (EthLib.Cryptography.Bls.Fp.inverse (toFp (ofLE (inputBytes c.cpu))))) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    (∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.output, h.status, h.pc, h.stack, h.saved, h.platform,
    fun p held outside => h.frame p held (fun x => outside (.inr x)) (fun x => outside (.inl x))⟩

end Crypto.BlsFpInverse.RISCV64.Standard.Ambient

namespace Crypto.BlsFpInverse.X86_64.Standard.Ambient

example {fast base} (c : Call fast base) : (frame c.cpu).bytes + (returnArea c.cpu).bytes = 1008 := rfl
example {fast base} (c : Call fast base) : (specification fast).stepBound c = 500025 := rfl

example {fast base} (c : Call fast base) (env : c.Environment)
    (trace : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : (specification fast).scheduled c env trace out) :
    FullSchedule c env 0 c.cpu trace out ∧
    ∃ serial : X86.Cpu, ∀ p, ¬(scope fast base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := by
  obtain ⟨verified, serial, _, frame⟩ := run
  exact ⟨verified, (⟨serial, frame⟩ : ∃ serial : X86.Cpu,
    ∀ p, ¬(scope fast base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p)⟩

example {fast base} (c : Call fast base) (out : X86.Cpu) (h : ObservedResult c out) :
    resultBytes c.cpu out = toLE 48 (fromFp (EthLib.Cryptography.Bls.Fp.inverse (toFp (ofLE (inputBytes c.cpu))))) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ p, (scope fast base c.cpu).protected p → ¬(scope fast base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.value, h.code, h.pc, h.stack, h.live, h.saved, h.platform,
    fun p held outside => h.frame p held (fun x => outside (.inl x)) (fun x => outside (.inr x))⟩

end Crypto.BlsFpInverse.X86_64.Standard.Ambient
