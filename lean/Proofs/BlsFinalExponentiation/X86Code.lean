import Proofs.BlsFinalExponentiation.CallSites
import Proofs.BlsFp12Conjugate.X86Code
import Proofs.BlsFpMul.X86Code

namespace Crypto.BlsFinalExponentiation.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0x3d, 0x48, 0x0b, 0, 0] then some ⟨.bin .cmp .q (.reg .rax) (.imm 2888), 6⟩
  else Crypto.AES128CTR.X86_64.decodeChunk bytes

def capacity : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsi 0)), 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 2888), 6⟩, ⟨.jcc .ae 10, 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩, ⟨.jmp (.rel 428), 5⟩]

def capture : List Instr :=
  callerEnter 8#64 4 ++ capacity ++ [mov .rbx .rdx, mov .rbp .rdi,
    ⟨.lea .q .r12 (fromReg .rsi 8), 4⟩,
    ⟨.lea .q .r13 {ripRel := true, disp := BitVec.ofInt 64 (x86ExponentDelta - x86ExponentOffset - 7)}, 7⟩]

def baseReg : Argument → GPR
  | .data .input => .rbp
  | .data .result => .rbx
  | .data _ => .r12
  | .exponent _ => .r13

def address (dst base : GPR) (offset : Nat) : Instr :=
  let sib := if base = .rsp ∨ base = .r12 then 1 else 0
  let disp := if offset = 0 ∧ base ≠ .rbp ∧ base ≠ .r13 then 0 else if offset ≤ 127 then 1 else 4
  ⟨.lea .q dst (fromReg base (BitVec.ofNat 64 offset)), 3 + sib + disp⟩

def arguments (site : Site) : List Instr :=
  ([.rdi, .rsi, .rdx].zip site.arguments).map (fun (r, operand) => address r (baseReg operand) operand.offset)

def call (adx : Bool) (site : Site) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (Op.x86Delta adx site.op - offset - 5))), 5⟩

def code (adx : Bool) : List Instr :=
  capture ++ ((plan.zip x86CallSites).map (fun (site, off) => arguments site ++ [call adx site off])).flatten ++
    returnCode 8#64 4

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

set_option maxRecDepth 28000 in
theorem exact_code (adx : Bool) :
    (instructions adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

end Crypto.BlsFinalExponentiation.X86_64
