import Proofs.Secp256k1Verify.Match
import Proofs.Secp256k1Verify.X86CallCode
import Proofs.Secp256k1Sign.X86ResidueReplay

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign.X86_64 (fetchWords reduction)
open Crypto.ChaCha20.X86_64 (fromReg)

def compareR : List Instr :=
  [⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rsp 544)),8⟩,
   ⟨.bin .xor .q (.reg .r9) (.mem (fromReg .rsp 552)),8⟩,
   ⟨.bin .xor .q (.reg .r10) (.mem (fromReg .rsp 560)),8⟩,
   ⟨.bin .xor .q (.reg .r11) (.mem (fromReg .rsp 568)),8⟩,
   ⟨.bin .or .q (.reg .r8) (.reg .r9),3⟩,
   ⟨.bin .or .q (.reg .r10) (.reg .r11),3⟩,
   ⟨.bin .or .q (.reg .r8) (.reg .r10),3⟩,
   ⟨.setcc .e (.reg .rbp),4⟩]

def checkX := (fetchWords 480 ++ reduction) ++ compareR

set_option maxRecDepth 95000
set_option maxHeartbeats 120000000

theorem compare_bytes : span 188 24 = checkX := by decide +kernel

theorem compare_checked : checkFragment 987 checkX = true := by
  decide +kernel

end Crypto.Secp256k1.Verify.X86_64
