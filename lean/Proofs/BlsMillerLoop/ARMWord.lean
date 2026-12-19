import Proofs.BlsMillerLoop.ARMEffects
import Proofs.BlsMillerLoop.Transfer
import Proofs.BlsFp12CyclotomicPow.ARMIndexed

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12CyclotomicPow.ARM64 (again copy_flags moveEvents)
open Arm64

theorem square_move (s : Arm64.State) (i : Fin 72)
    (idx : s.readReg64 .x9 = BitVec.ofNat 64 (8 * i.val))
    (read : s.mem.canRead (s.readReg64 .x22 + s.readReg64 .x9) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x19 + s.readReg64 .x9) 8 = true) :
    let mid := runDecoded (copyBody true) s
    let t := runDecoded [again] mid
    mid.status = s.status ∧ t.status = s.status ∧ mid.pc = s.pc+16#64 ∧
    t.pc = (if i.val+1 = 72 then s.pc+20#64 else s.pc) ∧
    t.mem = s.mem.write64 (s.readReg64 .x19 + s.readReg64 .x9)
      (s.mem.read64 (s.readReg64 .x22 + s.readReg64 .x9)) ∧
    t.readReg64 .x9 = BitVec.ofNat 64 (8 * (i.val+1)) ∧ t.sp = s.sp ∧
    decodedEvents (copyBody true) s ++ [instructionObservation again mid] =
      moveEvents s.pc s.sp (s.readReg64 .x22) (s.readReg64 .x19) (s.readReg64 .x9) (i.val+1 == 72) := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at read write idx
  rw [idx] at read write
  have flags := copy_flags i
  change ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (8 * i.val) + 8#64) (18446744073709551039#64) true).2 = _ at flags
  simp (config := {decide := true}) [copyBody, again, runDecoded, decodedEvents, moveEvents,
    instructionObservation, dataAccesses, addImm, execInstWithSvc, execLdr, execStr, execAddSubImm,
    evalAddSub, evalAddrMode, extendVal, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, idx, read, write,
    addWithCarry64_add, BitVec.add_assoc, flags, Nat.mul_succ, BitVec.ofNat_add]
  by_cases last : i.val = 71 <;> simp [last]

#print axioms square_move

end Crypto.BlsMillerLoop.ARM64
