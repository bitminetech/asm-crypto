import Proofs.BlsFpSqrtEqual

example (a : Nat) : Crypto.BlsFpSqrt.reference a =
    ((EthLib.Cryptography.Bls.Fp.sqrt (Crypto.BlsFp6Mul.toFp a)).toOption.map Crypto.BlsFp6Mul.fromFp) := rfl
example (a : Nat) (h : a < Crypto.BlsFpNeg.modulus) :
    Crypto.BlsFpSqrt.reference a = none ↔
      ¬ ∃ y : EthLib.Cryptography.Bls.Fp, y * y = Crypto.BlsFp6Mul.toFp a :=
  Crypto.BlsFpSqrt.failure_iff_not_square a h
example (a : Nat) (h : a < Crypto.BlsFpNeg.modulus) :
    let root := EthLib.Cryptography.Bls.Fp.powNat (Crypto.BlsFp6Mul.toFp a) Crypto.BlsFpSqrt.exponent
    Crypto.BlsFpSqrt.reference a =
      if Crypto.BlsFp6Mul.fromFp (root * root) = a then some (Crypto.BlsFp6Mul.fromFp root) else none :=
  Crypto.BlsFpSqrt.reference_of_candidate a h

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.ARM64.Standard.Ambient.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.ARM64.Standard.Ambient.bls_fp_sqrt.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.bls_fp_sqrt.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Baseline.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Baseline.bls_fp_sqrt.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Accelerated.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Accelerated.bls_fp_sqrt.equal

example {base : BitVec 64} (c : Crypto.BlsFpSqrt.ARM64.Standard.Ambient.Call base) (env : c.Environment)
    (bad : Crypto.BlsFpSqrt.reference (Crypto.BlsFpSqrt.ARM64.Standard.inputValue c.cpu) = none) :
    ∃ out events, Crypto.BlsFpSqrt.ARM64.Standard.Ambient.Scheduled c env events out ∧
      Crypto.BlsFpSqrt.ARM64.Standard.Ambient.Result c out ∧ events.length ≤ Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧
      ∀ e ∈ events, ∀ p, (Crypto.BlsFpSqrt.ARM64.Standard.outputArea c.cpu).Contains p →
        ¬(Crypto.ARM64.Imported.observedAccessEvent e).writes p :=
  Crypto.BlsFpSqrt.ARM64.Standard.Ambient.bls_fp_sqrt.equal.referenceAndSafety.2 c env bad

example {base : Crypto.RISCV64.Addr} (c : Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.Call base) (env : c.Environment)
    (bad : Crypto.BlsFpSqrt.reference (Crypto.BlsFpSqrt.RISCV64.Standard.inputValue c.cpu) = none) :
    ∃ out events, Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.Scheduled c env events out ∧
      Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.Result c out ∧ events.length ≤ Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (Crypto.BlsFpSqrt.RISCV64.Standard.outputArea c.cpu).Contains p →
        ¬(Crypto.RISCV64.memoryEvent a).writes p :=
  Crypto.BlsFpSqrt.RISCV64.Standard.Ambient.bls_fp_sqrt.equal.referenceAndSafety.2 c env bad

example {fast : Bool} {base : X86.Val} (c : Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Call fast base) (env : c.Environment)
    (bad : Crypto.BlsFpSqrt.reference (Crypto.BlsFpSqrt.X86_64.Standard.inputValue c.cpu) = none) :
    ∃ out events, Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Scheduled c env events out ∧
      Crypto.BlsFpSqrt.X86_64.Standard.Ambient.ObservedResult c out ∧ events.length ≤ Crypto.BlsFpSqrt.X86_64.Standard.instructionBound ∧
      ∀ e ∈ events, ∀ p, (Crypto.BlsFpSqrt.X86_64.Standard.outputArea c.cpu).Contains p →
        ¬(Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2).writes p :=
  (Crypto.BlsFpSqrt.X86_64.Standard.Ambient.bls_fp_sqrt.equal fast).referenceAndSafety.2 c env bad

namespace Crypto.BlsFpSqrt.ARM64.Standard.Ambient

example {base} (c : Call base) : (frame c.cpu).bytes = 1136 := rfl
example {base} (c : Call base) : specification.stepBound c = 231000 := rfl

example {base} (c : Call base) (env : c.Environment)
    (trace : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧
    ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

example {base} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.pc = c.cpu.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    (∀ n, reference (inputValue c.cpu) = some n →
      out.readReg64 .x0 = 0#64 ∧
      (Crypto.BlsFpNeg.ARM64.readWords out.mem (outputArea c.cpu).base).value = n) ∧
    (reference (inputValue c.cpu) = none → out.readReg64 .x0 = 10#64 ∧
      ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) := by
  refine ⟨h.returns, h.abi, ?_, ?_, ?_⟩
  · intro n yes
    exact ⟨by simpa [status, yes] using h.code, h.value n yes⟩
  · intro no
    exact ⟨by simpa [status, no] using h.code, h.failure no⟩
  · exact fun p held away => h.frame p held (fun x => away (.inr x)) (fun x => away (.inl x))

end Crypto.BlsFpSqrt.ARM64.Standard.Ambient

namespace Crypto.BlsFpSqrt.RISCV64.Standard.Ambient

example {base} (c : Call base) : (frame c.cpu).bytes = 1216 := rfl
example {base} (c : Call base) : specification.stepBound c = 502030 := rfl

example {base} (c : Call base) (env : c.Environment)
    (trace : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env trace out) :
    (∃ final, Crypto.BlsFpPow.RISCV64.Standard.SailPath env.schedule 0 env.machine c.cpu trace final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final) ∧
    (∃ serial, Native base c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) := run

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : Result c out) :
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    (∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
    (∀ n, reference (inputValue c.cpu) = some n →
      out.reg 10#5 = 0#64 ∧
      (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (outputArea c.cpu).base).value = n) ∧
    (reference (inputValue c.cpu) = none → out.reg 10#5 = 10#64 ∧
      ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) := by
  refine ⟨h.pc, h.stack, h.saved, h.platform, ?_, ?_, ?_⟩
  · intro n yes
    exact ⟨by simpa [status, yes] using h.code, h.value n yes⟩
  · intro no
    exact ⟨by simpa [status, no] using h.code, h.failure no⟩
  · exact fun p held away => h.frame p held (fun x => away (.inr x)) (fun x => away (.inl x))

end Crypto.BlsFpSqrt.RISCV64.Standard.Ambient

namespace Crypto.BlsFpSqrt.X86_64.Standard.Ambient

example {fast base} (c : Call fast base) : (frame c.cpu).bytes + (returnArea c.cpu).bytes = 1104 := rfl
example {fast base} (c : Call fast base) : (specification fast).stepBound c = 512000 := rfl

example {fast base} (c : Call fast base) (env : c.Environment)
    (trace : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : (specification fast).scheduled c env trace out) :
    FullSchedule c env 0 c.cpu trace out := run.1

example {fast base} (c : Call fast base) (out : X86.Cpu) (h : ObservedResult c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
      c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ n, reference (inputValue c.cpu) = some n →
      out.regs.get .rax = 0#64 ∧
      (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputArea c.cpu).base).value = n) ∧
    (reference (inputValue c.cpu) = none → out.regs.get .rax = 10#64 ∧
      ∀ p, (outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
    (∀ p, (scope fast base c.cpu).protected p → ¬(scope fast base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) := by
  refine ⟨h.pc, h.stack, h.saved, h.platform, ?_, ?_, ?_⟩
  · intro n yes
    exact ⟨by simpa [status, yes] using h.code, h.value n yes⟩
  · intro no
    exact ⟨by simpa [status, no] using h.code, h.failure no⟩
  · exact fun p held away => h.frame p held (fun x => away (.inl x)) (fun x => away (.inr x))

end Crypto.BlsFpSqrt.X86_64.Standard.Ambient
