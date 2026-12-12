import Proofs.BlsFp2SubStandardEqual

open Crypto.Baseline
open Crypto.BlsFp2SubStandard
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp2)

example (a b : Element) :
    ethlibReference a b =
      let r : Fp2 := EthLib.Cryptography.Fp2.sub
        ⟨toFp (ofLE a.c0), toFp (ofLE a.c1)⟩ ⟨toFp (ofLE b.c0), toFp (ofLE b.c1)⟩
      (fromFp r.c0, fromFp r.c1) := rfl

namespace Crypto.BlsFp2SubStandard.ARM64

example : Stateless.Equal bls_fp2_sub.requirements := bls_fp2_sub.equal

example {base} (c : Call base) :
    (left c.cpu).base = c.cpu.readReg64 .x0 ∧ (right c.cpu).base = c.cpu.readReg64 .x1 ∧
    (dst c.cpu).base = c.cpu.readReg64 .x2 ∧
    (left c.cpu).bytes = 96 ∧ (right c.cpu).bytes = 96 ∧ (dst c.cpu).bytes = 96 ∧
    specification.stepBound c = 92 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 92; decide +kernel⟩

example {base} (c : Call base) (out : Arm64.State) (r : VerifiedResult c out) :
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    values out.mem (dst c.cpu) = ethlibReference (memInput left c.cpu) (memInput right c.cpu) :=
  ⟨r.native.status, r.native.ret, r.native.stack, r.native.ethlib⟩

end Crypto.BlsFp2SubStandard.ARM64

namespace Crypto.BlsFp2SubStandard.X86_64

example : Stateless.Equal (bls_fp2_sub.requirements false) := bls_fp2_sub.baseline
example : Stateless.Equal (bls_fp2_sub.requirements true) := bls_fp2_sub.accelerated

example {sha base} (c : Call sha base) :
    (left c.cpu).base = c.cpu.regs.get .rdi ∧ (right c.cpu).base = c.cpu.regs.get .rsi ∧
    (dst c.cpu).base = c.cpu.regs.get .rdx ∧
    (left c.cpu).bytes = 96 ∧ (right c.cpu).bytes = 96 ∧ (dst c.cpu).bytes = 96 ∧
    (frame c.cpu).bytes = 32 ∧ (outerLink c.cpu).bytes = 8 ∧
    (specification sha).stepBound c = 121 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 121; decide +kernel⟩

example {sha base} (c : Call sha base) (out : X86.Cpu) (r : VerifiedResult c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    coefficientValues out (dst c.cpu) = ethlibReference (resultWords c.cpu (left c.cpu)) (resultWords c.cpu (right c.cpu)) :=
  ⟨r.status, r.returns, r.stack, r.value⟩

end Crypto.BlsFp2SubStandard.X86_64

namespace Crypto.BlsFp2SubStandard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree readGpr)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

example : Stateless.Equal bls_fp2_sub.requirements := bls_fp2_sub.equal

example {base} (c : Call base) :
    (left c.cpu).base = c.cpu.reg 10#5 ∧ (right c.cpu).base = c.cpu.reg 11#5 ∧
    (destination c.cpu).base = c.cpu.reg 12#5 ∧
    (left c.cpu).bytes = 96 ∧ (right c.cpu).bytes = 96 ∧ (destination c.cpu).bytes = 96 ∧
    (stack c.cpu).bytes = 32 ∧ specification.stepBound c = 221 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change stepCount = 221; decide +kernel⟩

example {base} (c : Call base) (out : Output) (r : VerifiedResult c out) :
    out.native.reg 10#5 = 0#64 ∧ out.native.pc = c.cpu.reg 1#5 ∧
    out.native.reg 2#5 = c.cpu.reg 2#5 ∧
    coefficientValues out.native (destination c.cpu) =
      ethlibReference (coefficients c.cpu (left c.cpu)) (coefficients c.cpu (right c.cpu)) ∧
    readGpr out.sail 3#5 = readGpr c.machine 3#5 ∧ readGpr out.sail 4#5 = readGpr c.machine 4#5 :=
  ⟨r.native.status, r.native.returns, r.native.registers 2#5 (by decide +kernel),
    r.native.value, r.saved 3#5 (by decide +kernel), r.saved 4#5 (by decide +kernel)⟩

example {base} (c : Call base) (env : Environment c) trace (out : Output)
    (run : specification.scheduled c env trace out) :
    SailRun env.schedule 0 c.machine c.cpu trace out.sail out.native ∧
    StateAgrees out.sail out.native ∧ SystemRegistersAgree c.machine out.sail :=
  ⟨run.1, run.2.1, run.2.2.1⟩

end Crypto.BlsFp2SubStandard.RISCV64
