import Proofs.BlsFp2MulFp.CallSites
import Proofs.BlsFpMul.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2MulFp.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def address (dst base : GPR) (delta : Val) (width : Nat) : Instr := ⟨.lea .q dst (fromReg base delta), width⟩

def capture : List Instr := callerEnter 8#64 4 ++ [mov .rbx .rdi, mov .rbp .rsi, mov .r12 .rdx]

def arguments : Site → List Instr
  | .low => [address .rdi .rbx 0 3, address .rsi .rbp 0 4, address .rdx .r12 0 4]
  | .high => [address .rdi .rbx 48 4, address .rsi .rbp 48 4, address .rdx .r12 0 4]

def call (site : Site) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86MulDelta - site.x86Offset - 5))), 5⟩

def code : List Instr :=
  capture ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ returnCode 8#64 4

theorem exact_code :
    x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2MulFp.X86_64
