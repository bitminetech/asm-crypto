import Proofs.Secp256k1Verify.X86Finish
import Proofs.Secp256k1Verify.X86Calls

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.P256.PointLoad.X86_64 (moveArgument)

def pointers : List Instr :=
  [moveArgument .r12 .rdi,moveArgument .r13 .rsi,moveArgument .r14 .rdx,moveArgument .rbx .rcx,
   ⟨.lea .q .r15 {ripRel := true, disp := 6156#64},7⟩,
   ⟨.lea .q .rsi (fromReg .rsp 0),4⟩,moveArgument .rdi .r12]

set_option maxRecDepth 92000
set_option maxHeartbeats 40000000

theorem pointer_bytes : span 7 7 = pointers := by decide +kernel

theorem pointers_checked :
    checkFragment 17 pointers = true := by
  decide +kernel

end Crypto.Secp256k1.Verify.X86_64
