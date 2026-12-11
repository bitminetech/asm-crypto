import Proofs.Ed25519PointEncode.AllEqual

open Crypto.Baseline
open Crypto.Ed25519.PointEncode

example (p : PointBytes) :
    reference p = (let (x, y) := affine p
      (0, EthLib.Base.ByteOrder.toLE 32 (y + (x % 2) * 2 ^ 255))) := rfl

example : Stateless.Equal ARM64.crypto_ed25519_point_encode.requirements :=
  ARM64.crypto_ed25519_point_encode.equal

example : Stateless.Equal X86_64.crypto_ed25519_point_encode.requirements :=
  X86_64.crypto_ed25519_point_encode.equal

example : Stateless.Equal RISCV64.crypto_ed25519_point_encode.requirements :=
  RISCV64.crypto_ed25519_point_encode.equal

example : ARM64.instructionBound = 81784 := rfl
example : X86_64.instructionBound = 102479 := rfl
example : RISCV64.instructionBound = 128203 := rfl

section ARM64

open Arm64 in
example (s : State) :
    ARM64.inputRegion s = ⟨s.readReg64 .x0, 128⟩ ∧
    ARM64.outputRegion s = ⟨s.readReg64 .x1, 32⟩ ∧
    ARM64.stackRegion s = ⟨s.sp - 448#64, 448⟩ := ⟨rfl, rfl, rfl⟩

open Arm64 in
example {base} {c : ARM64.Invocation base} {out : State} (h : ARM64.ReferenceResult c out) :
    Crypto.Ed25519.FePow.ARM64.fieldAt out (c.cpu.readReg64 .x1) = (reference (ARM64.pointAt c.cpu)).2 ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    (∀ p, (ARM64.borrow base c.cpu).protected p → ¬(ARM64.borrow base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.encoding, h.status, h.returns, h.sp, h.frame⟩

end ARM64

section X86_64

example (base : X86.Val) : X86_64.specification.Call base = X86_64.Call base := rfl

example {base : X86.Val} (c : X86_64.Call base) (env : c.Environment) events out :
    X86_64.specification.scheduled c env events out =
      X86_64.ScheduledPath base c.auth env 0 c.cpu events out := rfl

open X86 in
example (s : Cpu) :
    X86_64.inputRegion s = ⟨s.regs.get .rdi, 128⟩ ∧
    X86_64.outputRegion s = ⟨s.regs.get .rsi, 32⟩ ∧
    X86_64.stackRegion s = ⟨s.regs.get .rsp - 392#64, 392⟩ ∧
    X86_64.returnRegion s = ⟨s.regs.get .rsp, 8⟩ := ⟨rfl, rfl, rfl, rfl⟩

open X86 in
example {base} {c : X86_64.Call base} {out : Cpu} (h : X86_64.ReferenceResult c out) :
    Crypto.Ed25519.FePow.X86_64.fieldAt out (c.cpu.regs.get .rsi) = (reference (X86_64.pointAt c.cpu)).2 ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ p, X86_64.readFootprint base c.cpu p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.bytes, h.status, h.pc, h.stack, h.platform, h.shared⟩

end X86_64

section RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (nativeInstruction NativeOp)

example (base : Addr) : RISCV64.specification.Call base = RISCV64.Call base := rfl

example {base : Addr} (c : RISCV64.Call base) (env : c.Environment) events out :
    RISCV64.specification.scheduled c env events out =
      (∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses
        env.schedule 0 env.machine c.cpu events next out ∧
        StateAgrees next out ∧ SystemRegistersAgree env.machine next) := rfl

open Crypto.RISCV64 in
example (s : CPU) :
    RISCV64.inputRegion s = ⟨s.reg 10#5, 128⟩ ∧
    RISCV64.outputRegion s = ⟨s.reg 11#5, 32⟩ ∧
    RISCV64.stackRegion s = ⟨s.reg 2#5 - 480#64, 480⟩ := ⟨rfl, rfl, rfl⟩

open Crypto.RISCV64 in
example {base} {c : RISCV64.Call base} {out : CPU} (h : RISCV64.ReferenceResult c out) :
    Crypto.Ed25519.FePow.RISCV64.fieldAt out (c.cpu.reg 11#5) = (reference (RISCV64.pointAt c.cpu)).2 ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ p, RISCV64.readFootprint base c.cpu p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.bytes, h.status, h.pc, h.stack, h.platform _ (.inl rfl), h.platform _ (.inr rfl), h.shared⟩

end RISCV64
