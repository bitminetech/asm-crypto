import Proofs.BlsFp2MulStandard.CallSites
import Proofs.BlsFpMul.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Image
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFpMul.X86_64 (mov)

def address (dst : GPR) : Slot → Instr
  | .left off => ⟨.lea .q dst (fromReg .rbp (BitVec.ofNat 64 off)), 4⟩
  | .right off => ⟨.lea .q dst (fromReg .r12 (BitVec.ofNat 64 off)), if off = 0 then 4 else 5⟩
  | .temporary off => ⟨.lea .q dst (fromReg .rsp (BitVec.ofNat 64 off)),
      if off = 0 then 4 else if off < 128 then 5 else 8⟩
  | .result off => ⟨.lea .q dst (fromReg .rbx (BitVec.ofNat 64 off)), if off = 0 then 3 else 4⟩

def capture : List Instr := callerEnter 200#64 7 ++ [mov .rbp .rdi, mov .r12 .rsi, mov .rbx .rdx]

def arguments (site : Site) : List Instr :=
  let parts := site.arguments
  [address .rdi parts.left, address .rsi parts.right, address .rdx parts.result]

def call (sha : Bool) (site : Site) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.op.x86Delta sha - site.x86Offset - 5))), 5⟩

def code (sha : Bool) : List Instr :=
  capture ++ sites.flatMap (fun site => arguments site ++ [call sha site]) ++
    (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 200#64 7)

set_option maxRecDepth 12000 in
theorem exact_code :
    x86Instructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some (code false) := by decide +kernel

set_option maxRecDepth 12000 in
theorem exact_sha_code :
    x86ShaInstructions.mapM Crypto.AES128CTR.X86_64.decodeChunk = some (code true) := by decide +kernel

end Crypto.BlsFp2MulStandard.X86_64
