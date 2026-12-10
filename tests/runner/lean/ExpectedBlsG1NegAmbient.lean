import Proofs.BlsG1NegCanonicalEqual

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.ARM64Actual.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.ARM64Actual.bls_g1_neg.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.RISCV64Actual.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.RISCV64Actual.bls_g1_neg.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.X86Profiles.Baseline.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.X86Profiles.Baseline.bls_g1_neg.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.X86Profiles.Accelerated.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.X86Profiles.Accelerated.bls_g1_neg.equal

example (s : Arm64.State) :
    Crypto.BlsG1Neg.ARM64Actual.frameRegion s =
      (⟨s.sp - 96#64, 96⟩ : Crypto.Baseline.Region) := rfl

example (s : Crypto.RISCV64.CPU) :
    Crypto.BlsG1Neg.RISCV64Actual.frameRegion s =
      (⟨s.reg 2#5 - 112#64, 112⟩ : Crypto.Baseline.Region) := rfl

example (s : X86.Cpu) :
    Crypto.BlsG1Neg.X86Profiles.frameRegion s =
      (⟨s.regs.get .rsp - 64#64, 64⟩ : Crypto.Baseline.Region) ∧
    Crypto.BlsG1Neg.X86Profiles.returnRegion s =
      (⟨s.regs.get .rsp, 8⟩ : Crypto.Baseline.Region) := ⟨rfl, rfl⟩

open Crypto.BlsG1Neg (Point Valid result_ethlib output_canonical)
open Crypto.BlsG1Neg.ARM64 (pointAt)
open Crypto.BlsG1Double (coordinates decode)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)
open EthLib.Cryptography.Bls (G1)

private def pointBytes (p : Point) := (p.x, p.y, p.z)

private def negatedBytes (p : Point) :=
  let xyz := coordinates (G1.neg (decode p))
  (toLE 48 xyz.1, toLE 48 xyz.2.1, toLE 48 xyz.2.2)

private theorem ethlibBytes {p q : Point} (valid : Valid p) (neg : Crypto.BlsG1Neg.Result p q) :
    pointBytes q = negatedBytes p := by
  have exactCoords := result_ethlib valid neg
  simp [pointBytes, negatedBytes, ← exactCoords, toLE_ofLE]

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.BlsG1Neg.ARM64 (Word)
open Crypto.ARM64.Imported (InstructionObservation)

example {base : Word} (c : Invocation base) (out : Arm64.State) (h : Result c out) :
    let input := pointAt c.cpu.mem (c.cpu.readReg64 .x0)
    let output := pointAt out.mem (c.cpu.readReg64 .x1)
    out.readReg64 .x0 = 0 ∧ pointBytes output = negatedBytes input ∧ Valid output :=
  ⟨h.status, ethlibBytes c.inputPoint h.value, output_canonical c.inputPoint h.value⟩

example {base : Word} (c : Invocation base) (env : c.Environment)
    (events : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env events out) :
    LinkedSchedule base env 0 c.cpu events out := run

example {base : Word} (c : Invocation base) (out : Arm64.State) (h : Result c out) :
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧ out.status = .Running ∧
    (∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
      c.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)) ∧ samePlatform c.cpu out ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.returns, h.stack, h.live, h.saved, h.platform, h.unchanged⟩
end Crypto.BlsG1Neg.ARM64Actual

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (OpSchedule StateAgrees SystemRegistersAgree polyInstruction)
open Crypto.Poly1305.RISCV64 (Op)

example {base : Addr} (c : Invocation base) (out : CPU) (h : Result c out) :
    let input := pointAt c.cpu.mem (source c.cpu)
    let output := pointAt out.mem (destination c.cpu)
    out.reg 10#5 = 0 ∧ pointBytes output = negatedBytes input ∧ Valid output :=
  ⟨h.status, ethlibBytes c.point h.reference, output_canonical c.point h.reference⟩

example {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) (run : specification.scheduled c env events out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 := run

example {base : Addr} (c : Invocation base) (out : CPU) (h : Result c out) :
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)) ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.returns, h.stack, h.saved, h.unchanged⟩
end Crypto.BlsG1Neg.RISCV64Actual

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.X86_64

example {accelerated : Bool} {base : Val} (c : Caller accelerated base) (out : Cpu) (h : Result c out) :
    let input := pointAt (byteView c.cpu.mem) (xSource c.cpu)
    let output := pointAt (byteView out.mem) (xDestination c.cpu)
    out.regs.get .rax = 0 ∧ pointBytes output = negatedBytes input ∧ Valid output :=
  ⟨h.status, ethlibBytes c.point h.reference, output_canonical c.point h.reference⟩

example {accelerated : Bool} {base : Val} (c : Caller accelerated base)
    (env : Environment (scope accelerated base c.cpu)) (events : List Event) (out : Cpu)
    (run : (specification accelerated).scheduled c env events out) :
    LinkedSchedule accelerated base c.authority env 0 c.cpu events out := run

example {accelerated : Bool} {base : Val} (c : Caller accelerated base) (out : Cpu) (h : Result c out) :
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.ms = none ∧ (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    ∀ p, (scope accelerated base c.cpu).protected p → ¬(scope accelerated base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  ⟨h.returns, h.stack, h.live, h.saved, h.platform, h.unchanged⟩
end Crypto.BlsG1Neg.X86Profiles
