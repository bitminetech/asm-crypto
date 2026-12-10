import Proofs.Ed25519FeAddEqual

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.Add.ARM64.Standard.ed25519_fe_add.requirements :=
  Crypto.Ed25519.Add.ARM64.Standard.ed25519_fe_add.equal

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.Add.X86_64.Standard.ed25519_fe_add.requirements :=
  Crypto.Ed25519.Add.X86_64.Standard.ed25519_fe_add.equal

example : Crypto.Baseline.Stateless.Equal Crypto.Ed25519.Add.RISCV64.Standard.ed25519_fe_add.requirements :=
  Crypto.Ed25519.Add.RISCV64.Standard.ed25519_fe_add.equal

example (a b : Crypto.X25519.Add.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.reference a b) =
      Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (EthLib.Base.ByteOrder.ofLE a + EthLib.Base.ByteOrder.ofLE b)) :=
  Crypto.Ed25519.Add.reference_value a b

example (a b : Crypto.X25519.Add.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.reference a b) % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE a + EthLib.Base.ByteOrder.ofLE b) % (2 ^ 255 - 19) :=
  Crypto.Ed25519.Add.reference_rfc a b

example {base} (c : Crypto.Ed25519.Add.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.Add.ARM64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.Add.ARM64.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Add.ARM64.Standard.inputs c.cpu).1).bytes + EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Add.ARM64.Standard.inputs c.cpu).2).bytes) % (2 ^ 255 - 19) := h.fieldValue

example {base} (c : Crypto.Ed25519.Add.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.Add.X86_64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.X86_64.memoryWords out (Crypto.Ed25519.Add.X86_64.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.X86_64.Standard.inputA c.cpu).bytes + EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.X86_64.Standard.inputB c.cpu).bytes) % (2 ^ 255 - 19) := h.fieldValue

example {base} (c : Crypto.Ed25519.Add.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.Add.RISCV64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.RISCV64.memoryWords out (Crypto.Ed25519.Add.RISCV64.resultAddr c.cpu)).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.RISCV64.Standard.inputA c.cpu).bytes + EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.RISCV64.Standard.inputB c.cpu).bytes) % (2 ^ 255 - 19) := h.fieldValue

example {base} (c : Crypto.Ed25519.Add.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.Add.ARM64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.Add.ARM64.Standard.resultAddr c.cpu)).bytes = Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Add.ARM64.Standard.inputs c.cpu).1).bytes + EthLib.Base.ByteOrder.ofLE ((Crypto.Ed25519.Add.ARM64.Standard.inputs c.cpu).2).bytes)) := h.exactRepresentative

example {base} (c : Crypto.Ed25519.Add.ARM64.Standard.Invocation base) (out : Arm64.State) (h : Crypto.Ed25519.Add.ARM64.Standard.Result c out) : out.readReg64 .x0 = 0 := h.status

example {base} (c : Crypto.Ed25519.Add.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.Add.X86_64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.X86_64.memoryWords out (Crypto.Ed25519.Add.X86_64.resultAddr c.cpu)).bytes = Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.X86_64.Standard.inputA c.cpu).bytes + EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.X86_64.Standard.inputB c.cpu).bytes)) := h.exactRepresentative

example {base} (c : Crypto.Ed25519.Add.X86_64.Standard.Invocation base) (out : X86.Cpu) (h : Crypto.Ed25519.Add.X86_64.Standard.Result c out) : out.regs.get .rax = 0 := h.status

example {base} (c : Crypto.Ed25519.Add.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.Add.RISCV64.Standard.Result c out) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.RISCV64.memoryWords out (Crypto.Ed25519.Add.RISCV64.Standard.resultAddr c.cpu)).bytes = Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.RISCV64.Standard.inputA c.cpu).bytes + EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.RISCV64.Standard.inputB c.cpu).bytes)) := h.exactRepresentative

example {base} (c : Crypto.Ed25519.Add.RISCV64.Standard.Invocation base) (out : Crypto.RISCV64.CPU) (h : Crypto.Ed25519.Add.RISCV64.Standard.Result c out) : out.reg 10#5 = 0 := h.status
