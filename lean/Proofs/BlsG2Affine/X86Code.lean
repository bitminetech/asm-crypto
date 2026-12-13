import Proofs.BlsG2Affine.CallSites
import Proofs.BlsFp6Mul.X86Code

namespace Crypto.BlsG2Affine.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.BlsFp6Mul.X86_64 (address)
open Crypto.ChaCha20.X86_64 (fromReg)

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
  (List.zip [GPR.rdi, .rsi, .rdx] site.nativeArguments).map fun (reg, operand) => operandInstruction reg operand

def call (site : Site) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.operation.x86Delta - offset - 5))), 5⟩

def copySetup (i : Fin 2) : List Instr :=
  [address .rcx .rsp 0, address .rdx .rbx (96 * i.val),
   ⟨.mov .d (.reg .r8) (.imm 12), 6⟩]

def copyLoop : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0)) (.reg .rax), 3⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩, ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩,
   ⟨.un .dec .d (.reg .r8), 3⟩, ⟨.jcc .ne (-19#64), 2⟩]

def afterCall (site : Site) : List Instr :=
  match site.output with
  | .output i => copySetup i ++ copyLoop
  | _ => []

def code : List Instr :=
  enter ++ ((calls.zip x86CallOffsets).map fun (site, offset) =>
    arguments site ++ [call site offset] ++ afterCall site).flatten ++ leave

theorem exact_code : x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by
  decide +kernel

theorem accelerated_wrapper : x86ShaInstructions = x86Instructions := by decide +kernel

end Crypto.BlsG2Affine.X86_64
