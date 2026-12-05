import Proofs.BlsFp2Square.CallSites
import Proofs.BlsFpMul.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2Square.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def address (dst base : GPR) (delta : Val) (width : Nat) : Instr := ⟨.lea .q dst (fromReg base delta), width⟩

def capture : List Instr := callerEnter 200#64 7 ++ [mov .rbx .rdi, mov .rbp .rsi]

def arguments : Site → List Instr
  | .sum => [address .rdi .rsp 0 4, address .rsi .rbp 0 4, address .rdx .rbp 48 4]
  | .difference => [address .rdi .rsp 48 5, address .rsi .rbp 0 4, address .rdx .rbp 48 4]
  | .cross => [address .rdi .rsp 96 5, address .rsi .rbp 0 4, address .rdx .rbp 48 4]
  | .real => [address .rdi .rbx 0 3, address .rsi .rsp 0 4, address .rdx .rsp 48 5]
  | .imaginary => [address .rdi .rbx 48 4, address .rsi .rsp 96 5, address .rdx .rsp 96 5]

def call (site : Site) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.op.x86Delta - site.x86Offset - 5))), 5⟩

def code : List Instr :=
  capture ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ returnCode 200#64 7

theorem exact_code :
    x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2Square.X86_64
