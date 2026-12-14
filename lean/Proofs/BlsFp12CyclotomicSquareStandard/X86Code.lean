import Proofs.BlsFp12CyclotomicSquareStandard.CallSites
import Proofs.BlsFp6Mul.X86Code

namespace Crypto.BlsFp12CyclotomicSquareStandard.X86_64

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
  callerEnter 488#64 7 ++ [mov .rbx .rsi, mov .rbp .rdi, Crypto.BlsFp6Mul.X86_64.address .r12 .rdi 288]

def leave : List Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 488#64 7

def baseRegister : SlotGroup → GPR
  | .input false => .rbp
  | .input true => .r12
  | .work => .rsp
  | .result => .rbx

def address (_offset : Nat) (reg : GPR) (operand : Operand) : Instr :=
  Crypto.BlsFp6Mul.X86_64.address reg (baseRegister operand.group) operand.offset

def arguments (site : Site) (offset : Nat) : List Instr :=
  (List.zip [GPR.rdi, .rsi, .rdx] site.arguments).map fun (reg, operand) => address offset reg operand

def call (site : Site) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 ((site.operation.x86Delta hasADX) - offset - 5))), 5⟩

def stages : List (Site × Nat) := plan.zip x86CallOffsets

def code : List Instr :=
  enter ++ (stages.map fun (site, offset) => arguments site offset ++ [call site offset]).flatten ++ leave

set_option maxRecDepth 16000 in
theorem exact_code : selectedInstructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

end Crypto.BlsFp12CyclotomicSquareStandard.X86_64
