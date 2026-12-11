import Proofs.Ed25519PointMul.AllEqual

open Crypto.Baseline Crypto.Ed25519.PointMul
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open EthLib.Base.ByteOrder (ofLE)

example (scalar : ScalarBytes) (point : PointBytes) (valid : WellFormed point) :
    reference scalar point valid = ofLE scalar • normalize point valid := rfl

example (scalar : ScalarBytes) : ofLE scalar < 2 ^ 256 := input_bound scalar

example (scalar : ScalarBytes) (i : Fin 256) :
    ScalarBit scalar i.val = (scalar[i.val / 8]'(by omega)).toBitVec.getLsbD (i.val % 8) :=
  scalarBit_byte scalar i

example (s : Arm64.State) : ARM64.stackRegion s = ⟨s.sp - 1216#64, 1216⟩ := rfl
example (s : X86.Cpu) : X86_64.stackRegion s = ⟨s.regs.get .rsp - 1160#64, 1160⟩ := rfl
example (s : X86.Cpu) : X86_64.returnRegion s = ⟨s.regs.get .rsp, 8⟩ := rfl
example (s : Crypto.RISCV64.CPU) : RISCV64.stackRegion s = ⟨s.reg 2#5 - 1248#64, 1248⟩ := rfl

example : Stateless.Equal ARM64.crypto_ed25519_point_mul.requirements :=
  ARM64.crypto_ed25519_point_mul.equal
example {base} (c : ARM64.Invocation base) : ARM64.specification.stepBound c = 847701 := rfl

example {base} {c : ARM64.Invocation base} {out} (r : ARM64.ActualResult c out) :
    out.readReg64 .x0 = 0 ∧
    Result (ARM64.scalarAt c.cpu (ARM64.inputScalar c.cpu).base)
      (Crypto.Ed25519.PointAdd.ARM64.pointAt c.cpu (ARM64.inputPoint c.cpu).base)
      (Crypto.Ed25519.PointAdd.ARM64.pointAt out (ARM64.outputPoint c.cpu).base) c.inputValid :=
  ⟨r.returns.status, r.value⟩

example : Stateless.Equal X86_64.crypto_ed25519_point_mul.requirements :=
  X86_64.crypto_ed25519_point_mul.equal
example {base} (c : X86_64.Call base) : X86_64.specification.stepBound c = 878691 := rfl

example {base} {c : X86_64.Call base} {out} (r : X86_64.SerialResult c out) :
    out.regs.get .rax = 0 ∧
    Result (X86_64.scalarAt c.cpu (X86_64.scalarRegion c.cpu).base)
      (Crypto.Ed25519.PointAdd.X86_64.pointAt c.cpu (X86_64.inputRegion c.cpu).base)
      (Crypto.Ed25519.PointAdd.X86_64.pointAt out (X86_64.outputRegion c.cpu).base) c.inputValid :=
  ⟨r.status, r.result⟩

example : Stateless.Equal RISCV64.crypto_ed25519_point_mul.requirements :=
  RISCV64.crypto_ed25519_point_mul.equal
example {base} (c : RISCV64.Call base) : RISCV64.specification.stepBound c = 1350773 := rfl

example {base} {c : RISCV64.Call base} {out} (r : RISCV64.ReferenceResult c out) :
    out.reg 10#5 = 0 ∧
    Result (RISCV64.scalarAt c.cpu (RISCV64.scalarRegion c.cpu).base)
      (Crypto.Ed25519.PointAdd.RISCV64.pointAt c.cpu (RISCV64.inputRegion c.cpu).base)
      (Crypto.Ed25519.PointAdd.RISCV64.pointAt out (RISCV64.outputRegion c.cpu).base) c.inputValid :=
  ⟨r.status, r.value⟩

open Crypto.RISCV64.SailPort in
example {base} {c : RISCV64.Call base} (env : c.Environment) {events out}
    (path : RISCV64.Scheduled c env events out) :
    ∃ next, OpSchedule Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
      Crypto.Ed25519.PublicKey.RISCV64.NativeOp.width Crypto.Ed25519.PublicKey.RISCV64.NativeOp.step
      Crypto.Ed25519.PublicKey.RISCV64.NativeOp.accesses env.schedule 0 env.machine c.cpu events next out ∧
      StateAgrees next out ∧ SystemRegistersAgree env.machine next :=
  path

example {base} (c : ARM64.Invocation base)
    (env : Crypto.ARM64.Imported.BorrowEnvironment (ARM64.borrow base c.cpu) (fun _ => True)) (fpcr : BitVec 32) :
    ∃ out obs, ARM64.FramedSchedule base env ARM64.framedStep (ARM64.framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ obs ⟨out, fpcr⟩ ∧ obs.length ≤ 847701 ∧ ARM64.ActualResult c out :=
  ARM64.resultWithFPCR c env fpcr
