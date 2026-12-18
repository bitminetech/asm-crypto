import Proofs.BlsSimpleSwu.X86Capture
import Proofs.BlsSimpleSwu.X86Dispatch
import Proofs.BlsSimpleSwu.X86Return

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
namespace Crypto.BlsSimpleSwu.X86_64

open X86
open Crypto.BlsG1Uncompress.X86_64 (checkFragmentIn)

abbrev checkFragment (adx : Bool) := checkFragmentIn (instructions adx)

def scan := ((code false).drop 24).take 28

theorem scan_shape (adx : Bool) : ((code adx).drop 24).take 28 = scan := by
  cases adx <;> decide +kernel

def jump := ((code false).drop 63).take 1

theorem jump_shape (adx : Bool) : ((code adx).drop 63).take 1 = jump := by
  cases adx <;> decide +kernel

def copyX := ((code false).drop 85).take 50

theorem copyX_shape (adx : Bool) : ((code adx).drop 85).take 50 = copyX := by
  cases adx <;> decide +kernel

def firstTest := ((code false).drop 141).take 2

theorem firstTest_shape (adx : Bool) : ((code adx).drop 141).take 2 = firstTest := by
  cases adx <;> decide +kernel

def secondTest := ((code false).drop 153).take 2

theorem secondTest_shape (adx : Bool) : ((code adx).drop 153).take 2 = secondTest := by
  cases adx <;> decide +kernel

def copyPoint := ((code false).drop 161).take 98

theorem copyPoint_shape (adx : Bool) : ((code adx).drop 161).take 98 = copyPoint := by
  cases adx <;> decide +kernel

def signTest := ((code false).drop 259).take 3

theorem signTest_shape (adx : Bool) : ((code adx).drop 259).take 3 = signTest := by
  cases adx <;> decide +kernel

def returnOffset (ok : Bool) : Nat := if ok then 1159 else 1182

theorem capture_checked (adx : Bool) : checkFragment adx 0 capture = true := by
  cases adx <;> decide +kernel

theorem scan_checked (adx : Bool) : checkFragment adx 109 scan = true := by
  cases adx <;> decide +kernel

theorem jump_checked (adx : Bool) : checkFragment adx 280 jump = true := by
  cases adx <;> decide +kernel

theorem copyX_checked (adx : Bool) : checkFragment adx 427 copyX = true := by
  cases adx <;> decide +kernel

theorem firstTest_checked (adx : Bool) : checkFragment adx 653 firstTest = true := by
  cases adx <;> decide +kernel

theorem secondTest_checked (adx : Bool) : checkFragment adx 726 secondTest = true := by
  cases adx <;> decide +kernel

theorem copyPoint_checked (adx : Bool) : checkFragment adx 773 copyPoint = true := by
  cases adx <;> decide +kernel

theorem signTest_checked (adx : Bool) : checkFragment adx 1120 signTest = true := by
  cases adx <;> decide +kernel

theorem return_checked (adx : Bool) (ok : Bool) : checkFragment adx (returnOffset ok) (ReturnLane ok) = true := by
  cases adx <;> cases ok <;> decide +kernel

#print axioms scan_shape
#print axioms jump_shape
#print axioms copyX_shape
#print axioms firstTest_shape
#print axioms secondTest_shape
#print axioms copyPoint_shape
#print axioms signTest_shape
#print axioms capture_checked
#print axioms scan_checked
#print axioms jump_checked
#print axioms copyX_checked
#print axioms firstTest_checked
#print axioms secondTest_checked
#print axioms copyPoint_checked
#print axioms signTest_checked
#print axioms return_checked

end Crypto.BlsSimpleSwu.X86_64
