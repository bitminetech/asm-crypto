import Proofs.AES128CTR.ARM64Sbox
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def coefficientLoad : Arm64.Instr :=
  .ldr .W64 .X64 false .x17 (.RegOffset .x21 .x20 .UXTX 3)

def multiplyControl : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x20 .x20 1#12 false, .bCond .GE (-108#64)]

def multiplyDisplacements : Vector Nat 4 := #v[0, 128, 192, 64]

def multiplyPrelude (offset : Nat) : List Arm64.Instr :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).map
      (fun i => .moveWide .W64 .MOVZ (sboxRegister (i + 9)) 0#16 0) ++
    [.addSubImm .W64 .ADD .x21 .sp (BitVec.ofNat 12 offset) false,
     .moveWide .W64 .MOVZ .x20 7#16 0]

private def fragment (offset count : Nat) : BitVec 64 → Arm64.Program :=
  routineImage ((sboxInstructions.drop (offset / 4)).take count)

set_option maxRecDepth 4096 in
theorem multiply_prelude_bound (site : Fin 4) :
    checkStraightLine (fragment (multiplySites.get site - 40) 10) 0
      (multiplyPrelude (multiplyDisplacements.get site)) = true := by
  fin_cases site <;> decide +kernel

set_option maxRecDepth 4096 in
theorem multiply_loop_bound (site : Fin 4) :
    checkStraightLine (fragment (multiplySites.get site + 36) 1) 0 [coefficientLoad] = true ∧
    checkStraightLine (fragment (multiplySites.get site + 104) 2) 0 multiplyControl = true := by
  fin_cases site <;> decide +kernel

def coefficientAddress (s : Arm64.State) : BitVec 64 := s.readReg64 .x21 + (s.readReg64 .x20 <<< (3 : Nat))

private theorem coefficient_load_step (s : Arm64.State)
    (readable : s.mem.canRead (coefficientAddress s) 8 = true) :
    runDecoded [coefficientLoad] s = (s.writeReg64 .x17 (s.mem.read64 (coefficientAddress s))).advancePC := by
  simp only [coefficientAddress, Arm64.Reg.x21, Arm64.Reg.x20] at readable
  simp [coefficientLoad, coefficientAddress, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.extendVal, Arm64.State.writeReg, Arm64.Memory.readSized,
    Arm64.Reg.x17, Arm64.Reg.x20, Arm64.Reg.x21, readable]

set_option maxRecDepth 4096 in
theorem coefficient_load_effect (s : Arm64.State)
    (readable : s.mem.canRead (coefficientAddress s) 8 = true) :
    let out := runDecoded [coefficientLoad] s
    out.readReg64 .x17 = s.mem.read64 (coefficientAddress s) ∧
      squareInputs out = squareInputs s ∧ squareOutputs out = squareOutputs s ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 4#64 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 := by
  rw [coefficient_load_step s readable]
  constructor
  · simp [Arm64.Reg.x17]
  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp (config := {decide := true}) [squareInputs, sboxRegister, Arm64.Reg.x17]
    · funext i
      fin_cases i <;> simp (config := {decide := true}) [squareOutputs, sboxRegister, Arm64.Reg.x17]
    · simp [Arm64.Reg.x17, Arm64.Reg.x20]
    · simp [Arm64.Reg.x17, Arm64.Reg.x21]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
theorem multiply_control_effect (s : Arm64.State) (index : Fin 8)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 index.val) :
    let out := runDecoded multiplyControl s
    out.pc = (if index = 0 then s.pc + 8#64 else s.pc - 104#64) ∧
      out.readReg64 .x20 = BitVec.ofNat 64 index.val - 1#64 ∧
      squareInputs out = squareInputs s ∧ squareOutputs out = squareOutputs s ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x21 = s.readReg64 .x21 := by
  change s.readReg64 (.gpr 20#5) = _ at counter
  have flags : ∀ i : Fin 8, (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2.n =
      (i == 0) ∧ (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2.v = false := by
    decide +kernel
  have signed := flags index
  have difference (w : BitVec 64) : (Arm64.AddWithCarry64 w 0xfffffffffffffffe#64 true).1 = w - 1#64 :=
    addWithCarry64_sub w 1#64
  have n := signed.1
  have v := signed.2
  change (Arm64.AddWithCarry64 (BitVec.ofNat 64 index.val) 0xfffffffffffffffe#64 true).2.n = (index == 0) at n
  change (Arm64.AddWithCarry64 (BitVec.ofNat 64 index.val) 0xfffffffffffffffe#64 true).2.v = false at v
  simp (config := {decide := true}) [multiplyControl, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
    Arm64.ConditionHolds, Arm64.Reg.x20, counter, difference, n, v, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  by_cases zero : index = 0 <;> simp (config := {decide := true}) [zero, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, BitVec.add_assoc]
  all_goals
    constructor <;> funext i <;> fin_cases i <;>
      simp (config := {decide := true}) [squareInputs, squareOutputs, sboxRegister, Arm64.State.readReg64,
        Arm64.RegFile.read]

/-- One pass through the Horner multiplication loop in the AES S-box. -/
def multiplyIteration (s : Arm64.State) : Arm64.State :=
  let shifted := runDecoded timesXCode s
  let loaded := runDecoded [coefficientLoad] shifted
  let added := runDecoded coefficientCode loaded
  runDecoded multiplyControl added

set_option maxRecDepth 4096 in
private theorem control_pointers (s : Arm64.State) : SboxPointers s (runDecoded multiplyControl s) := by
  let advanced := runDecoded [.addSubImm .W64 .SUBS .x20 .x20 1#12 false] s
  have arithmetic : SboxPointers s advanced := ⟨rfl, rfl⟩
  have branch (c : Arm64.State) : SboxPointers c (runDecoded [.bCond .GE (-108#64)] c) := by
    have pointers (pc : BitVec 64) : SboxPointers c (c.setPC pc) := ⟨rfl, rfl⟩
    change SboxPointers c (if Arm64.ConditionHolds .GE c.pstate = true then
      c.setPC (c.pc + (-108#64)) else c.advancePC)
    by_cases takeBranch : Arm64.ConditionHolds .GE c.pstate = true
    · rw [if_pos takeBranch]
      exact pointers _
    · rw [if_neg takeBranch]
      exact pointers (c.pc + 4#64)
  exact arithmetic.trans (branch advanced)

theorem multiplication_iteration_pointers (s : Arm64.State)
    (readable : s.mem.canRead (coefficientAddress s) 8 = true) : SboxPointers s (multiplyIteration s) := by
  let shifted := runDecoded timesXCode s
  obtain ⟨_, _, _, move, _⟩ := sbox_arithmetic_preserves_pointers s
  obtain ⟨_, mem, _, _, _⟩ := timesX_effect s
  obtain ⟨_, index, base⟩ := timesX_registers s
  have allowed : shifted.mem.canRead (coefficientAddress shifted) 8 = true := by
    change shifted.mem = _ at mem
    change shifted.readReg64 .x20 = _ at index
    change shifted.readReg64 .x21 = _ at base
    rw [mem, coefficientAddress, index, base]
    exact readable
  let loaded := runDecoded [coefficientLoad] shifted
  have load : SboxPointers shifted loaded := by
    change SboxPointers shifted (runDecoded [coefficientLoad] shifted)
    rw [coefficient_load_step shifted allowed]
    exact ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, added⟩ := sbox_arithmetic_preserves_pointers loaded
  exact (move.trans (load.trans added)).trans (control_pointers _)

set_option maxRecDepth 4096 in
theorem multiply_iteration_effect (s : Arm64.State) (i : Fin 8)
    (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (coefficientAddress s) 8 = true) :
    let out := multiplyIteration s
    squareOutputs out = multiplyStep (squareInputs s) (s.mem.read64 (coefficientAddress s)) (squareOutputs s) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.pc = (if i = 0 then s.pc + 112#64 else s.pc) := by
  let shifted := runDecoded timesXCode s
  obtain ⟨times, shiftedMem, shiftedLive, shiftedSP, shiftedPC⟩ := timesX_effect s
  obtain ⟨shiftedInputs, shiftedIndex, shiftedBase⟩ := timesX_registers s
  have address : coefficientAddress shifted = coefficientAddress s := by
    change shifted.readReg64 .x20 = _ at shiftedIndex
    change shifted.readReg64 .x21 = _ at shiftedBase
    rw [coefficientAddress, coefficientAddress, shiftedBase, shiftedIndex]
  have allowed : shifted.mem.canRead (coefficientAddress shifted) 8 = true := by
    rw [shiftedMem, address]
    exact readable
  let loaded := runDecoded [coefficientLoad] shifted
  obtain ⟨coeff, loadedInputs, loadedOutputs, loadedMem, loadedLive, loadedSP, loadedPC,
    loadedIndex, loadedBase⟩ := coefficient_load_effect shifted allowed
  let added := runDecoded coefficientCode loaded
  obtain ⟨result, addedMem, addedLive, addedSP, addedPC⟩ := coefficient_effect loaded
  obtain ⟨addedInputs, addedIndex, addedBase⟩ := coefficient_registers loaded
  have counter : added.readReg64 .x20 = BitVec.ofNat 64 i.val :=
    addedIndex.trans (loadedIndex.trans (shiftedIndex.trans index))
  obtain ⟨branch, count, keptInputs, keptOutputs, keptMem, keptLive, keptSP, keptBase⟩ :=
    multiply_control_effect added i counter
  refine ⟨?_, keptInputs.trans (addedInputs.trans (loadedInputs.trans shiftedInputs)),
    keptMem.trans (addedMem.trans (loadedMem.trans shiftedMem)),
    keptLive.trans (addedLive.trans (loadedLive.trans shiftedLive)),
    keptSP.trans (addedSP.trans (loadedSP.trans shiftedSP)), count,
    keptBase.trans (addedBase.trans (loadedBase.trans shiftedBase)), ?_⟩
  · change squareOutputs (runDecoded multiplyControl added) = _
    rw [keptOutputs, result, loadedInputs, shiftedInputs, loadedOutputs, times, coeff, shiftedMem, address]
    rfl
  · change (runDecoded multiplyControl added).pc = _
    rw [branch, addedPC, loadedPC, shiftedPC]
    by_cases zero : i = 0 <;> simp [zero, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def coefficientSlot (s : Arm64.State) (i : Nat) : BitVec 64 :=
  s.readReg64 .x21 + (BitVec.ofNat 64 i <<< (3 : Nat))

private def horner (a : Planes 64) (b : Nat → BitVec 64) (r : Planes 64) : Nat → Planes 64
  | 0 => r
  | n + 1 => horner a b (multiplyStep a (b n) r) n

def runMultiplication (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runMultiplication (multiplyIteration s) n

attribute [local irreducible] multiplyIteration

private theorem decrement_index (i : Fin 8) (positive : i.val ≠ 0) :
    BitVec.ofNat 64 i.val - 1#64 = BitVec.ofNat 64 (i.val - 1) := by
  revert positive
  exact (by decide +kernel : ∀ j : Fin 8, j.val ≠ 0 →
    BitVec.ofNat 64 j.val - 1#64 = BitVec.ofNat 64 (j.val - 1)) i

set_option maxRecDepth 4096 in
theorem multiply_loop_effect (s : Arm64.State) (n : Nat) (bound : n ≤ 8)
    (counter : 0 < n → s.readReg64 .x20 = BitVec.ofNat 64 (n - 1))
    (reads : ∀ i, i < n → s.mem.canRead (coefficientSlot s i) 8 = true) :
    let out := runMultiplication s n
    squareOutputs out = horner (squareInputs s) (fun i => s.mem.read64 (coefficientSlot s i)) (squareOutputs s) n ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.pc = (if n = 0 then s.pc else s.pc + 112#64) ∧
      SboxPointers s out := by
  induction n generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
  | succ n ih =>
    let index : Fin 8 := ⟨n, by omega⟩
    have start : s.readReg64 .x20 = BitVec.ofNat 64 index.val := counter (Nat.zero_lt_succ n)
    have address : coefficientAddress s = coefficientSlot s n := by
      rw [coefficientAddress, start, coefficientSlot]
    have allowed : s.mem.canRead (coefficientAddress s) 8 = true := by
      rw [address]
      exact reads n (Nat.lt_succ_self n)
    let next := multiplyIteration s
    obtain ⟨value, inputs, mem, live, sp, count, base, pc⟩ := multiply_iteration_effect s index start allowed
    have remainingIndex (positive : 0 < n) : next.readReg64 .x20 = BitVec.ofNat 64 (n - 1) :=
      count.trans (decrement_index index (by exact Nat.ne_of_gt positive))
    have sameSlot (i : Nat) : coefficientSlot next i = coefficientSlot s i := by
      change next.readReg64 .x21 = _ at base
      rw [coefficientSlot, coefficientSlot, base]
    have remainingReads (i : Nat) (inside : i < n) : next.mem.canRead (coefficientSlot next i) 8 = true := by
      rw [mem, sameSlot]
      exact reads i (Nat.lt_succ_of_lt inside)
    obtain ⟨result, inputsAfter, memAfter, liveAfter, spAfter, baseAfter, pcAfter, ptrAfter⟩ :=
      ih next (by omega) remainingIndex remainingReads
    dsimp only [runMultiplication, horner]
    refine ⟨?_, inputsAfter.trans inputs, memAfter.trans mem, liveAfter.trans live,
      spAfter.trans sp, baseAfter.trans base, ?_, (multiplication_iteration_pointers s allowed).trans ptrAfter⟩
    · have sameCoefficients : (fun i => next.mem.read64 (coefficientSlot next i)) =
          (fun i => s.mem.read64 (coefficientSlot s i)) := by
        funext i
        rw [mem, sameSlot]
      rw [result, inputs, sameCoefficients, value, address]
    · rw [pcAfter, pc]
      by_cases zero : n = 0
      · subst n
        rfl
      · have nonzero : index ≠ 0 := fun h => zero (congrArg Fin.val h)
        simp [zero, nonzero]

theorem multiplication_effect (s : Arm64.State) (counter : s.readReg64 .x20 = 7#64)
    (initial : squareOutputs s = fun _ => 0)
    (reads : ∀ i : Fin 8, s.mem.canRead (coefficientSlot s i.val) 8 = true) :
    let out := runMultiplication s 8
    squareOutputs out = multiply (squareInputs s) (fun i => s.mem.read64 (coefficientSlot s i.val)) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.pc = s.pc + 112#64 ∧ SboxPointers s out := by
  obtain ⟨result, rest⟩ := multiply_loop_effect s 8 (by decide) (fun _ => counter) (fun i hi => reads ⟨i, hi⟩)
  refine ⟨?_, rest⟩
  rw [result, initial]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem multiply_prelude_effect (s : Arm64.State) (site : Fin 4) :
    let offset := multiplyDisplacements.get site
    let out := runDecoded (multiplyPrelude offset) s
    squareInputs out = squareInputs s ∧ squareOutputs out = (fun _ => 0) ∧
      out.readReg64 .x20 = 7#64 ∧ out.readReg64 .x21 = s.sp + BitVec.ofNat 64 offset ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 40#64 := by
  fin_cases site <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals try (funext i; fin_cases i)
  all_goals
    simp (config := {decide := true}) [multiplyPrelude, multiplyDisplacements, runDecoded, squareInputs,
      squareOutputs, sboxRegister, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x20, Arm64.Reg.x21,
      Vector.get, addWithCarry64_add, BitVec.add_assoc]

def multiplyStack (site : Fin 4) (s : Arm64.State) : Arm64.State :=
  runMultiplication (runDecoded (multiplyPrelude (multiplyDisplacements.get site)) s) 8

private theorem multiply_prelude_pointers (s : Arm64.State) (site : Fin 4) :
    SboxPointers s (runDecoded (multiplyPrelude (multiplyDisplacements.get site)) s) := by
  fin_cases site <;> exact ⟨rfl, rfl⟩

theorem multiply_stack_effect (site : Fin 4) (s : Arm64.State)
    (reads : ∀ i : Fin 8, s.mem.canRead ((s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) +
      (BitVec.ofNat 64 i.val <<< (3 : Nat))) 8 = true) :
    let out := multiplyStack site s
    squareOutputs out = multiply (squareInputs s) (fun i => s.mem.read64
      ((s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) + (BitVec.ofNat 64 i.val <<< (3 : Nat)))) ∧
      squareInputs out = squareInputs s ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.pc = s.pc + 152#64 ∧ SboxPointers s out := by
  let loaded := runDecoded (multiplyPrelude (multiplyDisplacements.get site)) s
  obtain ⟨inputs, initial, index, base, mem, live, sp, pc⟩ := multiply_prelude_effect s site
  have address (i : Fin 8) : coefficientSlot loaded i.val =
      (s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) + (BitVec.ofNat 64 i.val <<< (3 : Nat)) := by
    change loaded.readReg64 .x21 = _ at base
    rw [coefficientSlot, base]
  have allowed (i : Fin 8) : loaded.mem.canRead (coefficientSlot loaded i.val) 8 = true := by
    rw [mem, address]
    exact reads i
  obtain ⟨result, inputsAfter, memAfter, liveAfter, spAfter, _, pcAfter, ptrAfter⟩ :=
    multiplication_effect loaded index initial allowed
  have coefficients : (fun i : Fin 8 => loaded.mem.read64 (coefficientSlot loaded i.val)) =
      fun i => s.mem.read64 ((s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) +
        (BitVec.ofNat 64 i.val <<< (3 : Nat))) := by
    funext i
    rw [mem, address]
  refine ⟨?_, inputsAfter.trans inputs, memAfter.trans mem, liveAfter.trans live, spAfter.trans sp,
    ?_, (multiply_prelude_pointers s site).trans ptrAfter⟩
  · change squareOutputs (runMultiplication loaded 8) = _
    rw [result, inputs, coefficients]
  · change (runMultiplication loaded 8).pc = _
    rw [pcAfter, pc]
    simp [BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
