import Proofs.BlsFp2MulNrCompatEqual
import Proofs.BlsFp2MulNrStandard.EthLibAdapter

open Crypto.Baseline
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.BlsFp2MulNrCompat

open Crypto.BlsFp2MulNr

example (a : Element)
    (ha0 : ofLE a.c0 < modulus)
    (ha1 : ofLE a.c1 < modulus) :
    BlsFp2MulNrStandard.ethlibReference a = reference a :=
  BlsFp2MulNrStandard.ethlib_agreement a ha0 ha1

-- The cross-platform runner's direct call.
example :
    let a : BlsFp2Add.Coefficients := ⟨⟨7, 0, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩
    reference a.bytes = (4, 10) ∧
    BlsFp2MulNrStandard.ethlibReference a.bytes = (4, 10) := by
  decide +kernel

namespace ARM64

example : Stateless.Equal specification.requirements := bls_fp2_mul_nr.equal

example {base} (c : Invocation base) : specification.stepBound c = 101 := rfl

example {base} (c : Invocation base) (out : Arm64.State) (r : Result c out) :
    (readCoefficients out.mem (c.cpu.readReg64 .x0)).values =
      reference (readCoefficients c.cpu.mem (c.cpu.readReg64 .x1)).bytes :=
  r.value

-- Construct a schedule for every admissible call without assuming an environment.
example {base} (c : Invocation base) :
    ∃ env out events, specification.scheduled c env events out ∧ specification.result c out := by
  let idle : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  let env : c.Environment :=
    ⟨fun _ s => s, fun _ _ => idle, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ => by simp [EnvironmentAccess, idle]⟩
  exact ⟨env, bls_fp2_mul_nr.equal.permittedDisclosures c env⟩

end ARM64

namespace X86_64

example : Stateless.Equal specification.requirements := bls_fp2_mul_nr.equal

example {base} (c : Invocation base) : specification.stepBound c = 138 := rfl

example {base} (c : Invocation base) (out : X86.Cpu) (r : Result c out) :
    (readCoefficients (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rdi)).values =
      reference (readCoefficients (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi)).bytes :=
  r.value

-- Construct a schedule for every admissible call without assuming an environment.
example {base} (c : Invocation base) :
    ∃ env out events, specification.scheduled c env events out ∧ specification.result c out := by
  let idle : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  let env : c.Environment :=
    ⟨fun _ s => s.mem, fun _ _ => idle, fun _ _ => KeepsBorrowed.refl _ _,
      fun _ _ => by simp [EnvironmentAccess, idle]⟩
  exact ⟨env, bls_fp2_mul_nr.equal.permittedDisclosures c env⟩

end X86_64

namespace RISCV64

example : Stateless.Equal sailTransfer.specification.requirements := bls_fp2_mul_nr.equal

example {base} (c : Invocation base) : specification.stepBound c = 303 := rfl

example {base} (c : Invocation base) (out : Crypto.RISCV64.CPU) (r : Result c out) :
    (readCoefficients out.mem (c.cpu.reg 10#5)).values =
      reference (readCoefficients c.cpu.mem (c.cpu.reg 11#5)).bytes :=
  r.value

-- Construct a schedule for every admissible call without assuming an environment.
open Crypto.RISCV64.SailPort in
example {base} (c : Invocation base) (m : Machine)
    (board : ScalarBoard m) (initial : StateAgrees m c.cpu)
    (placement : SailPlacement c.cpu (scopeAt c.cpu)) :
    ∃ env out events, sailTransfer.specification.scheduled c env events out ∧ sailTransfer.specification.result c out := by
  let idle : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  let core : c.Environment :=
    ⟨⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩, fun _ _ => idle,
      fun _ _ => by simp [EnvironmentAccess, idle]⟩
  let env : SailEnvironment c := ⟨core, m, board, initial, placement⟩
  exact ⟨env, bls_fp2_mul_nr.equal.permittedDisclosures c env⟩

end RISCV64

end Crypto.BlsFp2MulNrCompat
