import Proofs.BlsFp2SquareStandard.CallSites
import Proofs.BlsFpMul.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86 Image
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def address (dst base : GPR) (delta : Val) (width : Nat) : Instr := ⟨.lea .q dst (fromReg base delta), width⟩

def capture : List Instr := callerEnter 200#64 7 ++ [mov .rbx .rsi, mov .rbp .rdi]

def arguments : Site → List Instr
  | .sum => [address .rdi .rbp 0 4, address .rsi .rbp 48 4, address .rdx .rsp 0 4]
  | .difference => [address .rdi .rbp 0 4, address .rsi .rbp 48 4, address .rdx .rsp 48 5]
  | .cross => [address .rdi .rbp 0 4, address .rsi .rbp 48 4, address .rdx .rsp 96 5]
  | .real => [address .rdi .rsp 0 4, address .rsi .rsp 48 5, address .rdx .rbx 0 3]
  | .imaginary => [address .rdi .rsp 96 5, address .rsi .rsp 96 5, address .rdx .rbx 48 4]

def call (site : Site) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.op.x86Delta - site.x86Offset - 5))), 5⟩

def code : List Instr :=
  capture ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ returnCode 200#64 7

theorem exact_code :
    x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

theorem exact_sha_code :
    x86ShaInstructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2SquareStandard.X86_64
