import Proofs.Ed25519SubEqual

example (a b : Crypto.Reference.Curve25519Sub.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.reference a b) =
      Crypto.Reference.Curve25519Sub.foldedDifference (EthLib.Base.ByteOrder.ofLE a) (EthLib.Base.ByteOrder.ofLE b) :=
  Crypto.Ed25519.Sub.reference_value a b

example (a b : Crypto.Reference.Curve25519Sub.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.reference a b) % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE a + (2 ^ 255 - 19) - EthLib.Base.ByteOrder.ofLE b % (2 ^ 255 - 19)) % (2 ^ 255 - 19) :=
  Crypto.Ed25519.Sub.reference_rfc a b

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.Sub.ARM64.Standard.ed25519_fe_sub.requirements :=
  Crypto.Ed25519.Sub.ARM64.Standard.ed25519_fe_sub.equal

example {base} (c : Crypto.Ed25519.Sub.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.Sub.ARM64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.Sub.ARM64.Standard.resultAddr c.cpu)).bytes = Crypto.Reference.Curve25519Sub.foldedDifference (EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Sub.ARM64.Standard.inputs c.cpu).1).bytes) (EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Sub.ARM64.Standard.inputs c.cpu).2).bytes) :=
  h.exactRepresentative

example {base} (c : Crypto.Ed25519.Sub.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.Sub.ARM64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.Sub.ARM64.Standard.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Sub.ARM64.Standard.inputs c.cpu).1).bytes + (2 ^ 255 - 19) - EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Sub.ARM64.Standard.inputs c.cpu).2).bytes % (2 ^ 255 - 19)) % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.Sub.rfcPrime, Crypto.Ed25519.Sub.rfcDifference] using h.fieldValue

example {base} (c : Crypto.Ed25519.Sub.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.Sub.ARM64.Standard.Result c out) : out.readReg64 .x0 = 0 := h.status

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.Sub.X86_64.Standard.ed25519_fe_sub.requirements :=
  Crypto.Ed25519.Sub.X86_64.Standard.ed25519_fe_sub.equal

example {base} (c : Crypto.Ed25519.Sub.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.Sub.X86_64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.X86_64.memoryWords out (Crypto.Ed25519.Sub.X86_64.resultAddr c.cpu)).bytes = Crypto.Reference.Curve25519Sub.foldedDifference (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.X86_64.Standard.inputA c.cpu).bytes) (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.X86_64.Standard.inputB c.cpu).bytes) :=
  h.exactRepresentative

example {base} (c : Crypto.Ed25519.Sub.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.Sub.X86_64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.X86_64.memoryWords out (Crypto.Ed25519.Sub.X86_64.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.X86_64.Standard.inputA c.cpu).bytes + (2 ^ 255 - 19) - EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.X86_64.Standard.inputB c.cpu).bytes % (2 ^ 255 - 19)) % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.Sub.rfcPrime, Crypto.Ed25519.Sub.rfcDifference] using h.fieldValue

example {base} (c : Crypto.Ed25519.Sub.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.Sub.X86_64.Standard.Result c out) : out.regs.get .rax = 0 := h.status

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.Sub.RISCV64.Standard.ed25519_fe_sub.requirements :=
  Crypto.Ed25519.Sub.RISCV64.Standard.ed25519_fe_sub.equal

example {base} (c : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.Sub.RISCV64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.RISCV64.memoryWords out (Crypto.Ed25519.Sub.RISCV64.Standard.resultAddr c.cpu)).bytes = Crypto.Reference.Curve25519Sub.foldedDifference (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.RISCV64.Standard.inputA c.cpu).bytes) (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.RISCV64.Standard.inputB c.cpu).bytes) :=
  h.exactRepresentative

example {base} (c : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.Sub.RISCV64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.X25519.Add.RISCV64.memoryWords out (Crypto.Ed25519.Sub.RISCV64.Standard.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.RISCV64.Standard.inputA c.cpu).bytes + (2 ^ 255 - 19) - EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.RISCV64.Standard.inputB c.cpu).bytes % (2 ^ 255 - 19)) % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.Sub.rfcPrime, Crypto.Ed25519.Sub.rfcDifference] using h.fieldValue

example {base} (c : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.Sub.RISCV64.Standard.Result c out) : out.reg 10#5 = 0 := h.status
