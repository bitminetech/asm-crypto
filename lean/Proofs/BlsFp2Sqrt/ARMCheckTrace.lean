import Proofs.BlsFp2Sqrt.ARMCheckLoop
import Proofs.HMACSHA256.ARM64Ranges

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)

def checkEvent (pc sp : BitVec 64) (accesses : List DataAccess := []) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, accesses⟩

def checkEvents (pc sp a b : BitVec 64) (last : Bool) : List InstructionObservation :=
  [checkEvent pc sp [⟨false, a, 8⟩], checkEvent (pc + 4#64) sp [⟨false, b, 8⟩],
    checkEvent (pc + 8#64) sp, checkEvent (pc + 12#64) sp, checkEvent (pc + 16#64) sp,
    ⟨pc + 20#64, if last then pc + 24#64 else pc, sp, sp, []⟩]

private theorem check_prefix_trace (s : State)
    (left : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (right : s.mem.canRead (s.readReg64 .x14) 8 = true) :
    decodedEvents checkPrefix s = (checkEvents s.pc s.sp
      (s.readReg64 .x13) (s.readReg64 .x14) false).take 4 := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at left right
  simp (config := {decide := true}) [checkPrefix, checkPair, loadAdvance, accumulate,
    checkEvents, checkEvent, decodedEvents, instructionObservation, dataAccesses, execute,
    execInstWithSvc, execLdr, execLogicalShift, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, evalLogical, shiftVal, shift64, Memory.readSized, MemWidth.bytes,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, left, right, BitVec.add_assoc]

private theorem check_tail_trace (s : State) :
    decodedEvents (tail (-20#64)) s =
      [checkEvent s.pc s.sp,
        ⟨s.pc + 4#64, if s.readReg64 .x16 = 1#64 then s.pc + 8#64 else s.pc - 16#64,
          s.sp, s.sp, []⟩] := by
  have pc := congrArg State.pc (tail_state (-20#64) s)
  simp only [tail, runDecoded] at pc
  change (execute (repeatLoop (-20#64)) (execute decrement s)).pc = _ at pc
  simp only [tail, decodedEvents, instructionObservation, dataAccesses]
  have next := decrement_state s
  have sp : (execute decrement s).sp = s.sp := by rw [next]; rfl
  have nextPC : (execute decrement s).pc = s.pc + 4#64 := by rw [next]; rfl
  have endSP : (execute (repeatLoop (-20#64)) (execute decrement s)).sp = s.sp := by
    rw [branch_state]
    exact sp
  change ([⟨s.pc, (execute decrement s).pc, s.sp, (execute decrement s).sp, []⟩,
    ⟨(execute decrement s).pc, (execute (repeatLoop (-20#64)) (execute decrement s)).pc,
      (execute decrement s).sp, (execute (repeatLoop (-20#64)) (execute decrement s)).sp, []⟩] :
    List InstructionObservation) = _
  rw [sp, endSP, nextPC, pc]
  by_cases last : s.readReg64 .x16 = 1#64 <;> simp [checkEvent, last, BitVec.sub_eq_add_neg]

theorem pair_trace (s : State) (left : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (right : s.mem.canRead (s.readReg64 .x14) 8 = true) :
    decodedEvents checkPair s =
      checkEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) (s.readReg64 .x16 == 1#64) := by
  rw [show checkPair = checkPrefix ++ tail (-20#64) by decide +kernel, decodedEvents_append,
    check_prefix_trace s left right, prefix_state s left right, check_tail_trace]
  have counter : (compared s).readReg64 .x16 = s.readReg64 .x16 := rfl
  have pc : (compared s).pc = s.pc + 16#64 := rfl
  have sp : (compared s).sp = s.sp := rfl
  rw [counter, pc, sp]
  by_cases last : s.readReg64 .x16 = 1#64 <;>
    simp [checkEvents, checkEvent, last, BitVec.add_assoc, BitVec.add_sub_cancel]

def compareEvents (pc sp : BitVec 64) : Nat → BitVec 64 → BitVec 64 → List InstructionObservation
  | 0, _, _ => []
  | n + 1, left, right =>
    checkEvents pc sp left right (n == 0) ++ compareEvents pc sp n (left + 8#64) (right + 8#64)

theorem compare_loop_trace (n : Nat) (s : State) (small : n < 2^64)
    (counter : s.readReg64 .x16 = BitVec.ofNat 64 n)
    (left : readableWords s.mem n (s.readReg64 .x13))
    (right : readableWords s.mem n (s.readReg64 .x14)) :
    decodedEvents (compareLoop n) s =
      compareEvents s.pc s.sp n (s.readReg64 .x13) (s.readReg64 .x14) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨left, leftRest⟩ := left
    obtain ⟨right, rightRest⟩ := right
    let t := runDecoded checkPair s
    have mach := pair_state s left right
    have memory : t.mem = s.mem := by rw [show t = _ from mach]; rfl
    have sp : t.sp = s.sp := by rw [show t = _ from mach]; rfl
    have first : t.readReg64 .x13 = s.readReg64 .x13 + 8#64 := by rw [show t = _ from mach]; rfl
    have second : t.readReg64 .x14 = s.readReg64 .x14 + 8#64 := by rw [show t = _ from mach]; rfl
    have nextCount : t.readReg64 .x16 = BitVec.ofNat 64 n := by
      rw [show t = _ from mach]
      change s.readReg64 .x16 - 1#64 = _
      rw [counter, BitVec.ofNat_add]
      bv_omega
    have last : s.readReg64 .x16 = 1#64 ↔ n = 0 := by
      rw [counter]
      constructor
      · intro h
        have value := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at value
        omega
      · intro h
        subst n
        rfl
    have sameLast : (s.readReg64 .x16 == 1#64) = (n == 0) := by
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => beq_iff_eq.mpr (last.mp (beq_iff_eq.mp h)),
        fun h => beq_iff_eq.mpr (last.mpr (beq_iff_eq.mp h))⟩
    change decodedEvents (checkPair ++ compareLoop n) s = _
    rw [decodedEvents_append, pair_trace s left right, sameLast]
    change _ ++ decodedEvents (compareLoop n) t = _
    rw [ih t (by omega) nextCount (by rwa [memory, first]) (by rwa [memory, second]),
      sp, first, second, compareEvents]
    by_cases finish : n = 0
    · subst n
      rfl
    · have takesBranch : t.pc = s.pc := by
        rw [show t = _ from mach]
        change (if s.readReg64 .x16 = 1#64 then _ else _) = _
        rw [if_neg (fun h => finish (last.mp h))]
      rw [takesBranch]

end Crypto.BlsFp2Sqrt.ARM64
