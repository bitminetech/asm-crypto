import Proofs.BlsPairingCheck.ARMCopyStart
import Proofs.BlsFp12CyclotomicPow.ARMIndexed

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

open Crypto.BlsFp12CyclotomicPow.ARM64 (moveEvents again copy_flags)
theorem one_move (s : State) (i : Fin 72)
    (idx : s.readReg64 .x9 = BitVec.ofNat 64 (8 * i.val))
    (read : s.mem.canRead (s.readReg64 .x11 + s.readReg64 .x9) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + s.readReg64 .x9) 8 = true) :
    let mid := runDecoded copyBody s
    let t := runDecoded [again] mid
    mid.status = s.status ∧ t.status = s.status ∧ mid.pc = s.pc+16#64 ∧
    t.pc = (if i.val+1 = 72 then s.pc+20#64 else s.pc) ∧
    t.mem = s.mem.write64 (s.readReg64 .x20 + s.readReg64 .x9)
      (s.mem.read64 (s.readReg64 .x11 + s.readReg64 .x9)) ∧
    t.readReg64 .x9 = BitVec.ofNat 64 (8 * (i.val+1)) ∧ Preserved s t ∧ t.readReg64 .x11 = s.readReg64 .x11 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    decodedEvents copyBody s ++ [instructionObservation again mid] =
      moveEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x20) (s.readReg64 .x9) (i.val+1 == 72) := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at read write idx
  rw [idx] at read write
  have flags := copy_flags i
  change ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (8 * i.val) + 8#64) (18446744073709551039#64) true).2 = _ at flags
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [copyBody, again, runDecoded, decodedEvents, moveEvents,
    instructionObservation, dataAccesses, addImm, execInstWithSvc, execLdr, execStr, execAddSubImm,
    evalAddSub, evalAddrMode, extendVal, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, idx, read, write,
    addWithCarry64_add, BitVec.add_assoc, flags, Nat.mul_succ, BitVec.ofNat_add]
  all_goals by_cases last : i.val = 71 <;> simp [last]

#print axioms one_move

end Crypto.BlsPairingCheck.ARM64
