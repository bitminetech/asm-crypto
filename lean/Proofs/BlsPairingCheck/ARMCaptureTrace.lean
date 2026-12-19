import Proofs.BlsPairingCheck.ARMEnter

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

theorem install_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (p : s.readReg64 .x0 = l.pairs) (q : t.readReg64 .x0 = l.pairs)
    (ls : s.mem.canRead l.pairs 8 = true) (lt : t.mem.canRead l.pairs 8 = true) :
    decodedEvents install s = decodedEvents install t := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at p q
  simp (config := {decide := true}) [install,move,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,State.readReg64,State.readReg,
    State.writeReg,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,addImm,
    execAddSubImm,evalAddSub,execMoveWide,pc,sp,p,q,ls,lt]

theorem Begin.capture_public (h : Related start other) (a : Begin start) (b : Begin other)
    (eq : buffers start = buffers other) : captureEvents start = captureEvents other := by
  have pc := h.pc
  have sp : start.sp = other.sp := by
    exact congrArg Stack.sp h.stack
  have same : (pushed start).pc = (pushed other).pc := by rw [a.push.pc,b.push.pc,pc]
  have left := (pushed_args a.push).1
  have right := (pushed_args b.push).1
  rw [eq] at left
  have top : (pushed start).sp = (pushed other).sp := by rw [a.push.top,b.push.top];simp [Stack.body,BlsMillerLoop.ARM64.stack,sp]
  have can := a.can
  rw [eq] at can
  change decodedEvents (saveCode 96#64 ++ install) start = decodedEvents (saveCode 96#64 ++ install) other
  rw [decodedEvents_append,decodedEvents_append _ _ other,
    save_code_events start _ a.aligned a.bodyAligned a.writes,
    save_code_events other _ b.aligned b.bodyAligned b.writes,pc,sp]
  exact congrArg (List.append _) (install_public (l := buffers other) same top left right can b.can)

#print axioms install_public
#print axioms Begin.capture_public

end Crypto.BlsPairingCheck.ARM64
