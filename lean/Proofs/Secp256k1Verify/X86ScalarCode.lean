import Proofs.Secp256k1Verify.X86Input
import Proofs.Secp256k1Sign.X86Low
import Proofs.Secp256k1Sign.X86Store
import Proofs.Secp256k1Sign.X86Reduction

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Sign.X86_64 (reduction storeWords compareModulus)

open ECDH.X86_64 (combine)
open Crypto.Poly1305.X86_64 (loadWord)

def resetFlag : List Instr := [⟨.bin .xor .d (.reg .rbp) (.reg .rbp),2⟩]
def zeroGate (first : Bool) := combine ++ [⟨.jcc .e (if first then 1003 else 892),6⟩]
def boundR := compareModulus ++ [⟨.jcc .ae 970,6⟩]
def loadHalf : List Instr := [⟨.lea .q .rdx {ripRel := true,disp := 6298#64},7⟩]
def halfWord (carry : Bool) (reg : GPR) (off : Val) : List Instr :=
  [loadWord .rax .rdx off (if carry then 4 else 3),
   ⟨.bin (if carry then .sbb else .sub) .q (.reg .rax) (.reg reg),3⟩]
def compareHalf := halfWord false .r8 0 ++ halfWord true .r9 8 ++ halfWord true .r10 16 ++ halfWord true .r11 24
def boundS := (loadHalf ++ compareHalf) ++ [⟨.jcc .b 852,6⟩]

set_option maxRecDepth 90000
set_option maxHeartbeats 130000000

theorem resetFlag_bytes : span 17 1 = resetFlag := by decide +kernel

theorem resetFlag_checked :
    checkFragment 57 resetFlag = true := by
  decide +kernel

theorem readR_bytes : span 18 8 = loadInput .firstHalf := by decide +kernel

theorem readR_checked :
    checkFragment 59 (loadInput .firstHalf) = true := by
  decide +kernel

theorem zeroR_bytes : span 26 5 = zeroGate true := by decide +kernel

theorem zeroR_checked :
    checkFragment 86 (zeroGate true) = true := by
  decide +kernel

theorem boundR_bytes : span 31 9 = boundR := by decide +kernel

theorem boundR_checked :
    checkFragment 104 boundR = true := by
  decide +kernel

theorem saveR_bytes : span 40 4 = storeWords 544 := by decide +kernel

theorem saveR_checked :
    checkFragment 137 (storeWords 544) = true := by
  decide +kernel

theorem readS_bytes : span 44 8 = loadInput .secondHalf := by decide +kernel

theorem readS_checked :
    checkFragment 169 (loadInput .secondHalf) = true := by
  decide +kernel

theorem zeroS_bytes : span 52 5 = zeroGate false := by decide +kernel

theorem zeroS_checked :
    checkFragment 197 (zeroGate false) = true := by
  decide +kernel

theorem boundS_bytes : span 57 10 = boundS := by decide +kernel

theorem boundS_checked :
    checkFragment 215 boundS = true := by
  decide +kernel

theorem saveS_bytes : span 67 4 = storeWords 576 := by decide +kernel

theorem saveS_checked :
    checkFragment 255 (storeWords 576) = true := by
  decide +kernel

theorem readE_bytes : span 71 8 = loadInput .digest := by decide +kernel

theorem readE_checked :
    checkFragment 287 (loadInput .digest) = true := by
  decide +kernel

theorem reduceE_bytes : span 79 12 = reduction := by decide +kernel

theorem reduceE_checked :
    checkFragment 315 reduction = true := by
  decide +kernel

theorem saveE_bytes : span 91 4 = storeWords 608 := by decide +kernel

theorem saveE_checked :
    checkFragment 358 (storeWords 608) = true := by
  decide +kernel

end Crypto.Secp256k1.Verify.X86_64
