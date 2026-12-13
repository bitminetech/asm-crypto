import Proofs.BlsFp2Inverse.CallSites
import Proofs.BlsFpMul.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2Inverse.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def enter : List Instr := callerEnter 104#64 4 ++ [mov .rbx .rsi, mov .rbp .rdi]

def leave : List Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 104#64 4

def address (dst : GPR) (slot : Slot) : Instr :=
  match slot with
  | .input n => ⟨.lea .q dst (fromReg .rbp (BitVec.ofNat 64 n)), 4⟩
  | .temporary n => ⟨.lea .q dst (fromReg .rsp (BitVec.ofNat 64 n)), if n = 0 then 4 else 5⟩
  | .output n => ⟨.lea .q dst (fromReg .rbx (BitVec.ofNat 64 n)), if n = 0 then 3 else 4⟩

def arguments (site : Site) : List Instr :=
  match site with
  | .invertNorm => [mov .rdi .rbx, mov .rsi .rsp]
  | _ => (List.zip [GPR.rdi, .rsi, .rdx] site.arguments).map fun (reg, slot) => address reg slot

def callFor (accelerated : Bool) (site : Site) : Instr :=
  let offset := if accelerated then site.operation.x86ShaDelta else site.operation.x86Delta
  ⟨.call (.rel (BitVec.ofInt 64 (offset - site.x86Offset - 5))), 5⟩

def call (site : Site) := callFor false site

def codeFor (accelerated : Bool) : List Instr :=
  enter ++ (sites.map (fun site => arguments site ++ [callFor accelerated site])).flatten ++ leave

def code := codeFor false

theorem exact_code : x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some code := by
  decide +kernel

theorem exact_code_sha :
    x86ShaInstructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some (codeFor true) := by
  decide +kernel

end Crypto.BlsFp2Inverse.X86_64
