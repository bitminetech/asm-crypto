import Proofs.BlsFp12Inverse.Memory
import Proofs.BlsFp6Inverse.X86Code

namespace Crypto.BlsFp12Inverse.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFpMul.X86_64 (mov)

def enter : List Instr :=
  callerEnter 584#64 7 ++ [mov .rbx .rsi, mov .rbp .rdi]

def leave : List Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 584#64 7

def baseRegister : Group → GPR
  | .input => .rbp
  | .result => .rbx
  | .scratch => .rsp

def address (reg : GPR) (operand : Pointer) : Instr :=
  Crypto.BlsFp6Mul.X86_64.address reg (baseRegister operand.group) operand.offset

def arguments (site : Site) : List Instr :=
  (List.zip [GPR.rdi, .rsi, .rdx] site.arguments).map fun (reg, operand) =>
    address reg operand

def call (site : Site) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.operation.x86Delta - offset - 5))), 5⟩

def stages : List (Site × Nat) := plan.zip x86CallOffsets

def code : List Instr :=
  enter ++ (stages.map fun (site, offset) => arguments site ++ [call site offset]).flatten ++ leave

set_option maxRecDepth 16000 in
theorem exact_code : x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp12Inverse.X86_64
