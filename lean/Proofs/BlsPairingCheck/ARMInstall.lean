import Proofs.BlsPairingCheck.ARMSpill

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
open Crypto.BlsMillerLoop.ARM64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.ARM64 (savedRegister restoreCode frameReturnEvents restore_code_events)
open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile)
open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register)
open Crypto.BlsMillerLoop.ARM64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (saveCode save_code_events)
open Crypto.BlsMillerLoop.ARM64 (Writes)

open Crypto.HMACSHA256.ARM64 (writeWords_canRead decodedEvents_append)

def install : List Instr := [move .x19 .x0,move .x20 .x1,move .x21 .x2,.ldr .W64 .X64 false .x22 (.Offset .x19 0),
   addImm .x23 .x19 8,.moveWide .W64 .MOVZ .x24 0 0]

def installed (s : Arm64.State) := runDecoded install s

theorem capture_checked : checkStraightLine program 0 capture = true := by
  decide +kernel

theorem install_effect (pairs : s.readReg64 .x0 = l.pairs)
    (work : s.readReg64 .x1 = l.work) (out : s.readReg64 .x2 = l.valid)
    (count : (memory s).read64 l.pairs = BitVec.ofNat 64 l.count) (can : s.mem.canRead l.pairs 8 = true) :
    let t := installed s
    Preserved s t ∧ t.pc = s.pc + 24#64 ∧ memory t = memory s ∧
    Pointers l 0 l.count 0 t := by
  dsimp only
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at pairs work out
  change s.mem.read64 l.pairs = _ at count
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [installed,install,move,runDecoded,
    execInstWithSvc,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,execLogicalShift,evalLogical,shiftVal,shift64,BitVec.add_assoc,addImm,
    execAddSubImm,evalAddSub,addWithCarry64_add,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,pairs,work,out,count,can,Layout.start]
  all_goals rfl

#print axioms capture_checked
#print axioms install_effect

end Crypto.BlsPairingCheck.ARM64
