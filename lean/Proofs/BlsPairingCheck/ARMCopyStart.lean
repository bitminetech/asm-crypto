import Proofs.BlsPairingCheck.ARMDecision
import Proofs.BlsPairingCheck.Copy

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}

def readyCopy : List Arm64.Instr := copyStart
def wordCode : List Arm64.Instr := copyBody ++ [.bCond .NE (-16#64)]

def copyAt (j : Nat) : Nat := if j = 72 then 508 else 488

structure Index (l : Layout) (j : Nat) (s : Arm64.State) : Prop where
  idx : s.readReg64 .x9 = BitVec.ofNat 64 (8*j)
  fromTemp : s.readReg64 .x11 = l.temp

set_option maxHeartbeats 11000000 in
theorem copy_checked :
    checkStraightLine program 480 readyCopy = true ∧ checkStraightLine program 488 wordCode = true := by
  decide +kernel

theorem setup_copy (p : Pointers l i n k s) :
    let t := runDecoded readyCopy s
    Preserved s t ∧ t.pc = s.pc + 8#64 ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Index l 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [readyCopy,copyStart,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,addImm,execAddSubImm,evalAddSub,State.readReg,State.writeReg,execMoveWide,addWithCarry64_add,
    work,output,remn,cur,num,Layout.temp,BitVec.add_assoc]
  rfl

def startEvents (s : Arm64.State) : Trace := decodedEvents readyCopy s
def copyEvents (s : Arm64.State) : Trace := decodedEvents wordCode s

theorem start_limit (s : Arm64.State) : (startEvents s).length ≤ 3 :=
  (by decide : 2 ≤ 3)

theorem copy_limit (s : Arm64.State) : (copyEvents s).length ≤ 6 :=
  (by decide : 5 ≤ 6)

theorem start_events (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    startEvents s = startEvents t := by
  simp (config := {decide := true}) [startEvents,readyCopy,copyStart,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,addImm,execAddSubImm,evalAddSub,execMoveWide,State.advancePC,
    State.writeReg,State.writeReg64,sp,pc]

#print axioms copy_checked
#print axioms setup_copy
#print axioms start_limit
#print axioms copy_limit
#print axioms start_events

end Crypto.BlsPairingCheck.ARM64
