import Proofs.BlsSimpleSwu.RISCVCapture
import Proofs.BlsSimpleSwu.RISCVDispatch
import Proofs.BlsSimpleSwu.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)

def scanSetup := (code.drop 32).take 3

def scanBody := (code.drop 35).take 5

def scanTest := (code.drop 40).take 1

def jump := (code.drop 52).take 1

def copyXSetup := (code.drop 76).take 3

def copyXBody := (code.drop 79).take 6

def firstTest := (code.drop 91).take 1

def secondTest := (code.drop 102).take 1

def copyPointSetup := (code.drop 109).take 3

def copyPointBody := (code.drop 112).take 6

def signTest := (code.drop 118).take 3

def returnOffset (ok : Bool) : Nat := if ok then 370 else 430

theorem capture_checked : checkFragment 0 capture = true := by
  decide +kernel

theorem scanSetup_checked : checkFragment 106 scanSetup = true := by
  decide +kernel

theorem scanBody_checked : checkFragment 114 scanBody = true := by
  decide +kernel

theorem scanTest_checked : checkFragment 130 scanTest = true := by
  decide +kernel

theorem jump_checked : checkFragment 166 jump = true := by
  decide +kernel

theorem copyXSetup_checked : checkFragment 234 copyXSetup = true := by
  decide +kernel

theorem copyXBody_checked : checkFragment 244 copyXBody = true := by
  decide +kernel

theorem firstTest_checked : checkFragment 278 firstTest = true := by
  decide +kernel

theorem secondTest_checked : checkFragment 306 secondTest = true := by
  decide +kernel

theorem copyPointSetup_checked : checkFragment 324 copyPointSetup = true := by
  decide +kernel

theorem copyPointBody_checked : checkFragment 330 copyPointBody = true := by
  decide +kernel

theorem signTest_checked : checkFragment 348 signTest = true := by
  decide +kernel

theorem return_checked (ok : Bool) : checkFragment (returnOffset ok) (finish ok) = true := by
  cases ok <;> decide +kernel

#print axioms capture_checked
#print axioms scanSetup_checked
#print axioms scanBody_checked
#print axioms scanTest_checked
#print axioms jump_checked
#print axioms copyXSetup_checked
#print axioms copyXBody_checked
#print axioms firstTest_checked
#print axioms secondTest_checked
#print axioms copyPointSetup_checked
#print axioms copyPointBody_checked
#print axioms signTest_checked
#print axioms return_checked

end Crypto.BlsSimpleSwu.RISCV64
