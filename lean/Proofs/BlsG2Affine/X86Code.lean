import Proofs.BlsG2Affine.CallSites
import Proofs.BlsFp6Mul.X86Code

namespace Crypto.BlsG2Affine.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.BlsFp6Mul.X86_64 (address)

def enter : List Instr := callerEnter 296#64 7 ++ [mov .rbx .rsi, mov .rbp .rdi]

def leave : List Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 296#64 7

def baseRegister : Buffer → GPR
  | .input => .rbp
  | .temporary => .rsp
  | .output => .rbx

def operandInstruction (reg : GPR) (operand : Operand) : Instr :=
  address reg (baseRegister operand.buffer) operand.offset

def arguments (site : Site) : List Instr :=
  (List.zip [GPR.rdi, .rsi, .rdx] site.arguments).map fun (reg, operand) => operandInstruction reg operand

def call (site : Site) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.operation.x86Delta - offset - 5))), 5⟩

def code : List Instr :=
  enter ++ ((calls.zip x86CallOffsets).map fun (site, offset) =>
    arguments site ++ [call site offset]).flatten ++ leave

theorem exact_code : x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by
  decide +kernel

end Crypto.BlsG2Affine.X86_64
