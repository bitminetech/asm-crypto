import Proofs.BlsFp12MulStandard.Memory
import Proofs.BlsFp6Inverse.X86Code

namespace Crypto.BlsFp12MulStandard.X86_64

class FeatureProfile where
  accelerated : Bool

abbrev hasADX [FeatureProfile] : Bool := FeatureProfile.accelerated

def selectedInstructions [FeatureProfile] : List (Array UInt8) :=
  if hasADX then x86ShaInstructions else x86Instructions

theorem same_sites : x86ShaCallOffsets = x86CallOffsets := by decide +kernel

variable [FeatureProfile]

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFpMul.X86_64 (mov)

def enter : List Instr :=
  callerEnter 1160#64 7 ++ [mov .rbx .rdx, mov .rbp .rdi, mov .r12 .rsi]

def leave : List Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 1160#64 7

def baseRegister : Group → GPR
  | .other => .r12
  | .input => .rbp
  | .result => .rbx
  | .scratch | .sums => .rsp

def address (reg : GPR) (operand : Pointer) : Instr :=
  Crypto.BlsFp6Mul.X86_64.address reg (baseRegister operand.group) operand.offset

def arguments (site : Site) : List Instr :=
  (List.zip [GPR.rdi, .rsi, .rdx] site.arguments).map fun (reg, operand) =>
    address reg operand

def call (site : Site) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.operation.x86Delta hasADX - offset - 5))), 5⟩

def stages : List (Site × Nat) := plan.zip x86CallOffsets

def code : List Instr :=
  enter ++ (stages.map fun (site, offset) => arguments site ++ [call site offset]).flatten ++ leave

set_option maxRecDepth 16000 in
theorem exact_code : selectedInstructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

end Crypto.BlsFp12MulStandard.X86_64
