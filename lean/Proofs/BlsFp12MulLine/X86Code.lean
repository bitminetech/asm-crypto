import Proofs.BlsFp12MulLine.CallSites
import Proofs.BlsFp12Conjugate.X86Code
import Proofs.BlsFpMul.X86Code

namespace Crypto.BlsFp12MulLine.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def capture : List Instr := callerEnter 1352#64 7 ++ [mov .rbx .rdi, mov .rbp .rsi]

def baseReg : Operand → GPR
  | .line _ => .rbp
  | .writable (.accumulator _) => .rbx
  | .writable (.scratch _) => .rsp

def address (dst base : GPR) (offset : Nat) : Instr :=
  let sib := if base = .rsp ∨ base = .r12 then 1 else 0
  let disp := if offset = 0 ∧ base ≠ .rbp then 0 else if offset ≤ 127 then 1 else 4
  ⟨.lea .q dst (fromReg base (BitVec.ofNat 64 offset)), 3 + sib + disp⟩

def arguments (site : Site) : List Instr :=
  ([.rdi, .rsi, .rdx].zip site.arguments).map (fun (r, operand) => address r (baseReg operand) operand.offset)

def call (site : Site) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.callee.x86Delta - offset - 5))), 5⟩

def code : List Instr :=
  capture ++ ((plan.zip x86CallOffsets).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    returnCode 1352#64 7

set_option maxRecDepth 14000 in
theorem exact_code : x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12MulLine.X86_64
