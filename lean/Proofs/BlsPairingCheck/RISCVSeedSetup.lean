import Proofs.BlsPairingCheck.RISCVCaptureTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.RISCV64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)

def seedDest (s : Crypto.RISCV64.CPU) : Word := s.reg 18

def limbSetup : List Op := locate 29 (riscvOneDelta-56-44) ++
  [scalar (.addi 29 29 56) 4,scalar (.add 30 0 18) 2,scalar (.addi 7 0 6) 2]
def clearSetup : List Op := [scalar (.addi 30 18 48) 4,scalar (.addi 7 0 66) 4]

theorem seed_checked :
    checkFragment Image.riscvInstructions 44 limbSetup = true ∧
    checkFragment Image.riscvInstructions 60 copyCycle = true ∧
    checkFragment Image.riscvInstructions 78 clearSetup = true ∧
    checkFragment Image.riscvInstructions 86 zeroCycle = true := by
  decide +kernel

theorem prepare_limb (s : Crypto.RISCV64.CPU) (base : Word) (pc : s.pc = base + BitVec.ofNat 64 44) :
    let t := runDecoded limbSetup s
    SeedBlock s t 16#64 (memory s) ∧ t.reg 29 = oneBase base ∧ t.reg 30 = seedDest s ∧ t.reg 7 = 6#64 := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [limbSetup,memory,BlsMillerLoop.RISCV64.memory,seedDest,
      runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,locate,pc,oneBase,BitVec.add_assoc]

theorem prepare_clear (s : Crypto.RISCV64.CPU) :
    let t := runDecoded clearSetup s
    SeedBlock s t 8#64 (memory s) ∧ t.reg 30 = seedDest s + 48#64 ∧ t.reg 7 = BitVec.ofNat 64 66 := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [clearSetup,memory,BlsMillerLoop.RISCV64.memory,seedDest,
      runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

#print axioms seed_checked
#print axioms prepare_limb
#print axioms prepare_clear

end Crypto.BlsPairingCheck.RISCV64
