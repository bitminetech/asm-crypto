import Proofs.BlsPairingCheck.ARMCaptureTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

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
open Crypto.BlsMillerLoop.ARM64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)

def seedDest (s : Arm64.State) : Word := s.readReg64 .x20

def limbSetup : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta - 52 - 56)),
    addImm .x11 .x11 56,addImm .x12 .x20 0]
def clearSetup : List Instr := [addImm .x12 .x20 48]

theorem seed_checked :
    checkStraightLine program 52 limbSetup = true ∧
    checkStraightLine program 64 (List.replicate 3 pairCopy).flatten = true ∧
    checkStraightLine program 88 clearSetup = true ∧
    checkStraightLine program 92 (List.replicate 33 zeroPair) = true := by
  decide +kernel

theorem prepare_limb (s : Arm64.State) (base : Word) (pc : s.pc = base + BitVec.ofNat 64 52) :
    let t := runDecoded limbSetup s
    SeedBlock s t 12#64 (memory s) ∧ pairSource t = oneBase base ∧ pairTarget t = seedDest s := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [limbSetup,memory,BlsMillerLoop.ARM64.memory,seedDest,
      pairSource,pairTarget,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.evalAddSub,
      addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
      Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,pc,oneBase,BitVec.add_assoc]

theorem prepare_clear (s : Arm64.State) :
    let t := runDecoded clearSetup s
    SeedBlock s t 4#64 (memory s) ∧ pairTarget t = seedDest s + 48#64 := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [clearSetup,memory,BlsMillerLoop.ARM64.memory,seedDest,
      pairTarget,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.evalAddSub,
      addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
      Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write]

#print axioms seed_checked
#print axioms prepare_limb
#print axioms prepare_clear

end Crypto.BlsPairingCheck.ARM64
