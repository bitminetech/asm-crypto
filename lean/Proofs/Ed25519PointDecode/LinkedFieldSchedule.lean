import Proofs.Ed25519PointDecode.RISCV64FieldDataflow
import Proofs.Ed25519PointDecode.X86FieldArguments
import Proofs.Ed25519PointDecode.ARM64FieldArguments

namespace Crypto.Ed25519.PointDecode

open Crypto.RISCV64 (Reg)

def X86_64.FieldOperation.shared : X86_64.FieldOperation → RISCV64.FieldOperation
  | .mul => .mul
  | .add => .add
  | .sub => .sub
  | .pow => .pow
  | .freeze => .freeze

def ARM64.FieldOperation.shared : ARM64.FieldOperation → RISCV64.FieldOperation
  | .mul => .mul
  | .add => .add
  | .sub => .sub
  | .pow => .pow
  | .freeze => .freeze

private def x86Role : X86.GPR → Reg
  | .rdi => 10
  | .rsi => 11
  | .rdx => 12
  | .rbx => 8
  | .r12 => 18
  | _ => 0

private def armRole : Arm64.Reg → Reg
  | .x0 => 10
  | .x1 => 11
  | .x2 => 12
  | .x19 => 8
  | .x21 => 18
  | _ => 0

def X86_64.Argument.shared : X86_64.Argument → RISCV64.Argument
  | .register r => .regOffset (x86Role r) 0
  | .pointer .rsp n => .stack n
  | .pointer r n => .regOffset (x86Role r) n
  | .literal n =>
    .literal (if n = X86_64.coefficientOffset then RISCV64.coefficientOffset
      else if n = X86_64.exponentOffset then RISCV64.exponentOffset
      else if n = X86_64.sqrtMinusOneOffset then RISCV64.sqrtMinusOneOffset else 0)

def ARM64.Argument.shared : ARM64.Argument → RISCV64.Argument
  | .register r => .regOffset (armRole r) 0
  | .pointer .sp n => .stack n
  | .pointer r n => .regOffset (armRole r) n
  | .literal n =>
    .literal (if n = ARM64.coefficientOffset then RISCV64.coefficientOffset
      else if n = ARM64.exponentOffset then RISCV64.exponentOffset
      else if n = ARM64.sqrtMinusOneOffset then RISCV64.sqrtMinusOneOffset else 0)

set_option maxRecDepth 16000 in
theorem x86LinkedFieldSchedule :
    ∀ i : Fin 23,
      let x := X86_64.stageAt i
      let common := RISCV64.stageAt i
      x.operation.shared = common.call ∧
      x.args.map (fun arg => (x86Role arg.destination, arg.argument.shared)) = common.args := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem armLinkedFieldSchedule :
    ∀ i : Fin 23,
      let arm := ARM64.stageAt i
      let common := RISCV64.stageAt i
      arm.operation.shared = common.call ∧
      arm.args.map (fun arg => (armRole arg.1, arg.2.shared)) = common.args := by
  decide +kernel

end Crypto.Ed25519.PointDecode
