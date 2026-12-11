import Proofs.BlsFp2Sgn0Equal

set_option maxRecDepth 24000

open Crypto.Baseline
open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpCanonical (decode)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (Fp2)

example (low high : FieldElement) (lo : ofLE low < modulus) (hi : ofLE high < modulus) :
    Crypto.BlsFp2Sgn0.reference low high =
      BitVec.ofNat 64 (Fp2.sgn0 ⟨decode low lo, decode high hi⟩).toNat := by
  rw [Crypto.BlsFp2Sgn0.reference, dif_pos lo, dif_pos hi]

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)

example : Stateless.Equal bls_fp2_sgn0.requirements := bls_fp2_sgn0.equal

example {base} (c : AmbientInvocation base) :
    (inputRegion c.cpu).base = c.cpu.readReg64 .x0 ∧
    (outputRegion c.cpu).base = c.cpu.readReg64 .x1 ∧
    (inputRegion c.cpu).bytes = 96 ∧ (outputRegion c.cpu).bytes = 8 ∧
    (stackRegion c.cpu).bytes = 320 ∧ specification.stepBound c = 1001 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : AmbientInvocation base) :
    (readWords c.cpu.mem (coefficient c.cpu false).base).value < modulus ∧
    (readWords c.cpu.mem (coefficient c.cpu true).base).value < modulus :=
  ⟨c.lowCanonical, c.highCanonical⟩

example {base} (c : AmbientInvocation base) (out : State) (r : AmbientResult c out) :
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    out.mem.read64 (outputRegion c.cpu).base =
      reference (readWords c.cpu.mem (coefficient c.cpu false).base).bytes
        (readWords c.cpu.mem (coefficient c.cpu true).base).bytes ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨r.statusCode, r.returns, r.running, r.abi, r.value, r.frame⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace out
    (run : specification.scheduled c env trace out) :
    LinkedSchedule (imageAt base) env 0 c.cpu trace out := run

end Crypto.BlsFp2Sgn0.ARM64

namespace Crypto.BlsFp2Sgn0.X86_64

open X86
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)

example : Stateless.Equal bls_fp2_sgn0.requirements := bls_fp2_sgn0.equal

example {base} (c : AmbientInvocation base) :
    (inputRegion c.cpu).base = c.cpu.regs.get .rdi ∧
    (outputRegion c.cpu).base = c.cpu.regs.get .rsi ∧
    (inputRegion c.cpu).bytes = 96 ∧ (outputRegion c.cpu).bytes = 8 ∧
    (ownedStack c.cpu).bytes = 280 ∧ (linkRegion c.cpu).bytes = 8 ∧
    specification.stepBound c = 1316 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : AmbientInvocation base) :
    (readLimbs c.cpu.mem (coefficient c.cpu false).base).value < modulus ∧
    (readLimbs c.cpu.mem (coefficient c.cpu true).base).value < modulus :=
  ⟨c.lowCanonical, c.highCanonical⟩

example {base} (c : AmbientInvocation base) (out : Cpu) (r : Result c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (stack c.cpu) ∧
    stack out = stack c.cpu + 8#64 ∧ out.ms = none ∧ platformState out = platformState c.cpu ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    out.mem.readSize .q (outputRegion c.cpu).base =
      reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
        (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  ⟨r.statusCode, r.pc, r.sp, r.live, r.platform, r.saved, r.word, r.frame⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace out
    (run : specification.scheduled c env trace out) :
    LinkedSchedule (family base) c.authority env 0 c.cpu trace out := run

end Crypto.BlsFp2Sgn0.X86_64

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)

example : Stateless.Equal bls_fp2_sgn0.requirements := bls_fp2_sgn0.equal

example {base} (c : AmbientInvocation base) :
    (inputRegion c.cpu).base = c.cpu.regs.get .rdi ∧
    (outputRegion c.cpu).base = c.cpu.regs.get .rsi ∧
    (inputRegion c.cpu).bytes = 96 ∧ (outputRegion c.cpu).bytes = 8 ∧
    (ownedStack c.cpu).bytes = 280 ∧ (linkRegion c.cpu).bytes = 8 ∧
    specification.stepBound c = 872 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : AmbientInvocation base) :
    (readLimbs c.cpu.mem (coefficient c.cpu false).base).value < modulus ∧
    (readLimbs c.cpu.mem (coefficient c.cpu true).base).value < modulus :=
  ⟨c.lowCanonical, c.highCanonical⟩

example {base} (c : AmbientInvocation base) (out : Cpu) (r : Result c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (stack c.cpu) ∧
    stack out = stack c.cpu + 8#64 ∧ out.ms = none ∧ platformState out = platformState c.cpu ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    out.mem.readSize .q (outputRegion c.cpu).base =
      reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
        (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  ⟨r.statusCode, r.pc, r.sp, r.live, r.platform, r.saved, r.word, r.frame⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace out
    (run : specification.scheduled c env trace out) :
    LinkedSchedule (family base) c.authority env 0 c.cpu trace out := run

end Crypto.BlsFp2Sgn0.X86_64.ADX

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpCanonical.RISCV64 (savedReg)

example : Stateless.Equal bls_fp2_sgn0.requirements := bls_fp2_sgn0.equal

example {base} (c : AmbientInvocation base) :
    (inputRegion c.cpu).base = c.cpu.reg 10#5 ∧
    (outputRegion c.cpu).base = c.cpu.reg 11#5 ∧
    (inputRegion c.cpu).bytes = 96 ∧ (outputRegion c.cpu).bytes = 8 ∧
    (stackRegion c.cpu).bytes = 400 ∧ specification.stepBound c = 1791 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : AmbientInvocation base) :
    (readLimbs c.cpu.mem (coefficient c.cpu false).base).value < modulus ∧
    (readLimbs c.cpu.mem (coefficient c.cpu true).base).value < modulus :=
  ⟨c.lowCanonical, c.highCanonical⟩

example {base} (c : AmbientInvocation base) (out : CPU) (r : Result c out) :
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)) ∧
    (∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r) ∧
    out.mem.read64 (outputRegion c.cpu).base =
      reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
        (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨r.statusCode, r.returns, r.stack, r.saved, r.fixed, r.value, r.frame⟩

example {base} (c : AmbientInvocation base) (env : c.Environment) trace (out : CPU × Machine)
    (run : specification.scheduled c env trace out) :
    SailRun env.schedule 0 env.reference c.cpu trace out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.reference out.2 := run

end Crypto.BlsFp2Sgn0.RISCV64
