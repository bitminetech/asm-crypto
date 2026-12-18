import Proofs.BlsMillerDouble.RISCVPrepare
import Proofs.BlsG2Double.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 12600000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMillerDouble.Image
open Crypto.BlsMiller (Stage)
open Crypto.Poly1305.RISCV64 (Op scalar)
open Crypto.BlsG2Double.RISCV64 (testArgs testCycle)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def operations (sites : List (Stage × Nat)) : List Op :=
  sites.flatMap fun (s, site) => arguments s ++ [call s site]

def skip : Op := scalar (.branch .eq 5 0 248#64) 4

def copyArgs : List Op :=
  [scalar (.addi 29 20 672#64) 4, scalar (.addi 30 18 192#64) 4, scalar (.addi 7 0 12#64) 2]

def copyCycle : List Op :=
  [scalar (.load .double 28 29 0#64) 4, scalar (.store .double 28 30 0#64) 4,
   scalar (.addi 29 29 8#64) 2, scalar (.addi 30 30 8#64) 2, scalar (.addi 7 7 (-1#64)) 2,
   scalar (.branch .ne 7 0 (-14#64)) 4]

def release : List Op :=
  [scalar (.addi 10 0 0#64) 2, scalar (.load .double 1 2 768) 4,
   scalar (.load .double 9 2 776) 4, scalar (.load .double 18 2 784) 4,
   scalar (.load .double 19 2 792) 4, scalar (.load .double 20 2 800) 4,
   scalar (.addi 2 2 816#64) 4, scalar .ret 2]

def code := capture ++ operations firstSites ++ testArgs ++ testCycle ++ [skip] ++
  operations remainingSites ++ copyArgs ++ copyCycle ++ release

theorem exact_code :
    (riscvInstructions.take code.length).mapM Crypto.AES128CTR.RISCV64.decodeChunk = some (code.map .core) := by
  decide +kernel

theorem exact_fragments :
    checkFragment riscvInstructions 240 (testArgs.map .core) = true ∧
    checkFragment riscvInstructions 248 (testCycle.map .core) = true ∧
    checkFragment riscvInstructions 264 [.core skip] = true ∧
    schedule.valid remainingSites 268 484 = true ∧
    checkFragment riscvInstructions 484 (copyArgs.map .core) = true ∧
    checkFragment riscvInstructions 494 (copyCycle.map .core) = true ∧
    checkFragment riscvInstructions 512 (release.map .core) = true := by decide +kernel

#print axioms exact_code
#print axioms exact_fragments

end Crypto.BlsMillerDouble.RISCV64
