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

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.ARM64.Standard.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.ARM64.Standard.bls_fp_sqrt.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.RISCV64.Standard.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.RISCV64.Standard.bls_fp_sqrt.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.X86_64.Standard.StandardCall.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.X86_64.Standard.StandardCall.bls_fp_sqrt.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSqrt.X86_64.Standard.ADX.bls_fp_sqrt.requirements :=
  Crypto.BlsFpSqrt.X86_64.Standard.ADX.bls_fp_sqrt.equal

example {base : BitVec 64} (c : Crypto.BlsFpSqrt.ARM64.Standard.Invocation base) (env : c.Environment)
    (bad : Crypto.BlsFpSqrt.reference (Crypto.BlsFpSqrt.ARM64.Standard.inputValue c.cpu) = none) :
    ∃ out events, Crypto.ARM64.Linked.LinkedSchedule (Crypto.BlsFpSqrt.ARM64.Standard.imageAt base) env 0 c.cpu events out ∧
      Crypto.BlsFpSqrt.ARM64.Standard.Result c out ∧ events.length ≤ Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧
      ∀ e ∈ events, ∀ p, (Crypto.BlsFpSqrt.ARM64.Standard.outputArea c.cpu).Contains p →
        ¬(Crypto.ARM64.Imported.observedAccessEvent e).writes p :=
  Crypto.BlsFpSqrt.ARM64.Standard.bls_fp_sqrt.equal.referenceAndSafety.2 c env bad

example {base : Crypto.RISCV64.Addr} (c : Crypto.BlsFpSqrt.RISCV64.Standard.Invocation base) (env : c.Environment)
    (bad : Crypto.BlsFpSqrt.reference (Crypto.BlsFpSqrt.RISCV64.Standard.inputValue c.cpu) = none) :
    ∃ out events, Crypto.BlsFpSqrt.RISCV64.Standard.SailExecution c env events out ∧
      Crypto.BlsFpSqrt.RISCV64.Standard.Result c out ∧ events.length ≤ Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (Crypto.BlsFpSqrt.RISCV64.Standard.outputArea c.cpu).Contains p →
        ¬(Crypto.RISCV64.memoryEvent a).writes p :=
  Crypto.BlsFpSqrt.RISCV64.Standard.bls_fp_sqrt.equal.referenceAndSafety.2 c env bad

example {fast : Bool} {base : X86.Val} (c : Crypto.BlsFpSqrt.X86_64.Standard.Invocation fast base) (env : c.Environment)
    (bad : Crypto.BlsFpSqrt.reference (Crypto.BlsFpSqrt.X86_64.Standard.inputValue c.cpu) = none) :
    ∃ out events, Crypto.BlsFpSqrt.X86_64.Standard.Scheduled c env 0 c.cpu events out ∧
      Crypto.BlsFpSqrt.X86_64.Standard.ObservedResult c out ∧ events.length ≤ Crypto.BlsFpSqrt.X86_64.Standard.instructionBound ∧
      ∀ e ∈ events, ∀ p, (Crypto.BlsFpSqrt.X86_64.Standard.outputArea c.cpu).Contains p →
        ¬(Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2).writes p :=
  (Crypto.BlsFpSqrt.X86_64.Standard.bls_fp_sqrt.equal fast).referenceAndSafety.2 c env bad
