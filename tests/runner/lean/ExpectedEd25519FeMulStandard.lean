import Proofs.Ed25519FeMul

example (a b : Crypto.X25519.Add.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.FeMul.reference a b) =
      Crypto.X25519.Mul.reduceProduct (EthLib.Base.ByteOrder.ofLE a * EthLib.Base.ByteOrder.ofLE b) :=
  Crypto.Ed25519.FeMul.reference_value a b

example (a b : Crypto.X25519.Add.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.FeMul.reference a b) % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE a * EthLib.Base.ByteOrder.ofLE b) % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.FeMul.rfcPrime, Crypto.Ed25519.FeMul.rfcProduct] using Crypto.Ed25519.FeMul.reference_rfc a b

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.FeMul.ARM64.Standard.ed25519_fe_mul.requirements :=
  Crypto.Ed25519.FeMul.ARM64.ed25519_fe_mul.equal

example {base} (c : Crypto.Ed25519.FeMul.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.FeMul.ARM64.Standard.Result c out) :
    (Crypto.X25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.FeMul.ARM64.resultAddr c.cpu)).bytes = EthLib.Base.ByteOrder.toLE 32 (Crypto.X25519.Mul.reduceProduct
      (EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.ARM64.readWords c.cpu.mem (Crypto.Ed25519.FeMul.ARM64.leftAddr c.cpu)).bytes * EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.ARM64.readWords c.cpu.mem (Crypto.Ed25519.FeMul.ARM64.rightAddr c.cpu)).bytes)) := by
  simpa [Crypto.Ed25519.FeMul.reference] using h.exactBytes

example {base} (c : Crypto.Ed25519.FeMul.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.FeMul.ARM64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.FeMul.ARM64.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.ARM64.readWords c.cpu.mem (Crypto.Ed25519.FeMul.ARM64.leftAddr c.cpu)).bytes * EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.ARM64.readWords c.cpu.mem (Crypto.Ed25519.FeMul.ARM64.rightAddr c.cpu)).bytes) % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.FeMul.rfcPrime, Crypto.Ed25519.FeMul.rfcProduct] using h.rfcResidue

example {base} (c : Crypto.Ed25519.FeMul.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.FeMul.ARM64.Standard.Result c out) : out.readReg64 .x0 = 0 := h.status

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.FeMul.X86_64.Standard.ed25519_fe_mul.requirements :=
  Crypto.Ed25519.FeMul.X86_64.ed25519_fe_mul.equal

example {base} (c : Crypto.Ed25519.FeMul.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.FeMul.X86_64.Standard.Result c out) :
    (Crypto.X25519.Add.X86_64.memoryWords out (Crypto.Ed25519.FeMul.X86_64.resultAddr c.cpu)).bytes = EthLib.Base.ByteOrder.toLE 32 (Crypto.X25519.Mul.reduceProduct
      (EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.X86_64.memoryWords c.cpu (Crypto.Ed25519.FeMul.X86_64.leftAddr c.cpu)).bytes * EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.X86_64.memoryWords c.cpu (Crypto.Ed25519.FeMul.X86_64.rightAddr c.cpu)).bytes)) := by
  simpa [Crypto.Ed25519.FeMul.reference] using h.exactBytes

example {base} (c : Crypto.Ed25519.FeMul.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.FeMul.X86_64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.X86_64.memoryWords out (Crypto.Ed25519.FeMul.X86_64.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.X86_64.memoryWords c.cpu (Crypto.Ed25519.FeMul.X86_64.leftAddr c.cpu)).bytes * EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.X86_64.memoryWords c.cpu (Crypto.Ed25519.FeMul.X86_64.rightAddr c.cpu)).bytes) % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.FeMul.rfcPrime, Crypto.Ed25519.FeMul.rfcProduct] using h.rfcResidue

example {base} (c : Crypto.Ed25519.FeMul.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.FeMul.X86_64.Standard.Result c out) : out.regs.get .rax = 0 := h.status

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.FeMul.RISCV64.Standard.ed25519_fe_mul.requirements :=
  Crypto.Ed25519.FeMul.RISCV64.ed25519_fe_mul.equal

example {base} (c : Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.FeMul.RISCV64.Standard.Result c out) :
    (Crypto.X25519.Add.RISCV64.memoryWords out (Crypto.Ed25519.FeMul.RISCV64.resultAddr c.cpu)).bytes = EthLib.Base.ByteOrder.toLE 32 (Crypto.X25519.Mul.reduceProduct
      (EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.RISCV64.memoryWords c.cpu (Crypto.Ed25519.FeMul.RISCV64.leftAddr c.cpu)).bytes * EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.RISCV64.memoryWords c.cpu (Crypto.Ed25519.FeMul.RISCV64.rightAddr c.cpu)).bytes)) := by
  simpa [Crypto.Ed25519.FeMul.reference] using h.exactBytes

example {base} (c : Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.FeMul.RISCV64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.RISCV64.memoryWords out (Crypto.Ed25519.FeMul.RISCV64.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.RISCV64.memoryWords c.cpu (Crypto.Ed25519.FeMul.RISCV64.leftAddr c.cpu)).bytes * EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.RISCV64.memoryWords c.cpu (Crypto.Ed25519.FeMul.RISCV64.rightAddr c.cpu)).bytes) % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.FeMul.rfcPrime, Crypto.Ed25519.FeMul.rfcProduct] using h.rfcResidue

example {base} (c : Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.FeMul.RISCV64.Standard.Result c out) : out.reg 10#5 = 0 := h.status

