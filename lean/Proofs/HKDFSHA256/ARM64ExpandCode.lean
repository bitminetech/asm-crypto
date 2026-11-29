import Proofs.HKDFSHA256.Code
import Proofs.HMACSHA256.ARM64Frame
import Proofs.HMACSHA256.ARM64Ranges
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution decodeRange enteredState
  linked_range_observes localBodies programAt rangeEvents rangeSupported restoreCode restoreState
  return_code routineAddress runRange saveCode enter_code)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def expandProgram (base : Addr) : Arm64.Program := programAt expand (routineAddress base expand)

theorem expand_range {base : Addr} {off count : Nat} {s out : Arm64.State}
    (pc : s.pc = routineAddress base expand + BitVec.ofNat 64 off)
    (fits : off + 4 * count ≤ 2 ^ 64)
    (loaded : (expandProgram base).CodeLoaded s.mem)
    (supported : rangeSupported expand off count = true)
    (ran : runRange expand off count s = some out) (live : out.status = .Running) :
    LinkedExecution base s (rangeEvents expand off count s) out ∧
      (rangeEvents expand off count s).length = count :=
  linked_range_observes (by simp [localBodies]) pc fits loaded supported ran live

theorem expand_save_decoded : decodeRange expand 0 7 = some (saveCode 192#64) := by
  decide +kernel

theorem expand_restore_decoded : decodeRange expand 0x1e4 7 = some (restoreCode 192#64) := by
  decide +kernel

theorem expand_save (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base expand) (live : s.status = .Running)
    (loaded : (expandProgram base).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 192#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LinkedExecution base s (rangeEvents expand 0 7 s) (enteredState s 192#64) := by
  have ran : runRange expand 0 7 s = some (enteredState s 192#64) := by
    rw [runRange, expand_save_decoded, Option.map_some, enter_code _ _ aligned frameAligned write]
  exact (expand_range (by simpa using pc) (by decide) loaded (by decide +kernel) ran live).1

theorem expand_restore (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base expand + 0x1e4#64) (live : s.status = .Running)
    (loaded : (expandProgram base).CodeLoaded s.mem)
    (aligned : s.spAligned = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LinkedExecution base s (rangeEvents expand 0x1e4 7 s) (restoreState s 192#64) := by
  have ran : runRange expand 0x1e4 7 s = some (restoreState s 192#64) := by
    rw [runRange, expand_restore_decoded, Option.map_some, return_code _ _ aligned read]
  exact (expand_range pc (by decide) loaded (by decide +kernel) ran live).1

private def arguments : List Arm64.Instr := [
  .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
  .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
  .logicalShift .W64 .ORR .x21 .xzr .x3 .LSL 0,
  .logicalShift .W64 .ORR .x22 .xzr .x4 .LSL 0,
  .ldr .W64 .X64 false .x23 (.Offset .x2 0#64)]

def argumentState (s : Arm64.State) : Arm64.State :=
  let t := s.writeReg64 .x19 (s.readReg64 .x0)
  let t := t.writeReg64 .x20 (s.readReg64 .x1)
  let t := t.writeReg64 .x21 (s.readReg64 .x3)
  let t := t.writeReg64 .x22 (s.readReg64 .x4)
  let t := t.writeReg64 .x23 (s.mem.read64 (s.readReg64 .x2))
  t.setPC (s.pc + 20#64)

theorem expand_arguments (s : Arm64.State) (read : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runRange expand 0x1c 5 s = some (argumentState s) := by
  have decoded : decodeRange expand 0x1c 5 = some arguments := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp (config := {decide := true}) [arguments, argumentState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execLdr,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x2, BitVec.add_assoc]
  simp [show s.mem.canRead (s.regs.regs 2#5) 8 = true from read]

private def lengthGuard : List Arm64.Instr := [
  .moveWide .W64 .MOVZ .x0 2#16 0,
  .moveWide .W64 .MOVZ .x9 8160#16 0,
  .addSubShift .W64 .SUBS .xzr .x23 .x9 .LSL 0,
  .bCond .HI 424#64]

private theorem zero64_sub_eq (x y : Addr) :
    (Arm64.AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
  change ((Arm64.AddWithCarry64 x (~~~y) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    calc x = (x - y) + y := (BitVec.sub_add_cancel x y).symm
      _ = y := by rw [h, BitVec.zero_add]
  · rintro rfl
    simp

def lengthChecked (s : Arm64.State) : Arm64.State :=
  let t := (s.writeReg64 .x0 2#64).writeReg64 .x9 8160#64
  let flags := (Arm64.AddWithCarry64 (s.readReg64 .x23) (~~~8160#64) true).2
  ((t.setPState flags).setPC (s.pc + if 8160 < (s.readReg64 .x23).toNat then 436#64 else 16#64))

theorem expand_length_guard (s : Arm64.State) :
    runRange expand 0x30 4 s = some (lengthChecked s) := by
  have decoded : decodeRange expand 0x30 4 = some lengthGuard := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  let v : Addr := s.regs.regs 23#5
  have carries : (Arm64.AddWithCarry64 v 18446744073709543455#64 true).2.c =
      decide (8160 ≤ v.toNat) := carry64_sub_ge v 8160#64
  have zero : (Arm64.AddWithCarry64 v 18446744073709543455#64 true).2.z =
      (v == 8160#64) := zero64_sub_eq v 8160#64
  simp (config := {decide := true}) [lengthGuard, lengthChecked, runDecoded, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.State.writeReg,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x23, Arm64.ConditionHolds,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC,
    BitVec.add_assoc]
  rw [carries, zero]
  by_cases long : 8160 < v.toNat
  · have unequal : v ≠ 8160#64 := fun h => by simp [h] at long
    simp [v] at long unequal
    simp [v, long, Nat.le_of_lt long, unequal]
  · have result : ¬ 8160 ≤ v.toNat ∨ v = 8160#64 := by
      by_cases lower : 8160 ≤ v.toNat
      · right
        apply BitVec.eq_of_toNat_eq
        change v.toNat = 8160
        omega
      · exact .inl lower
    change ¬ 8160 < (s.regs.regs 23#5).toNat at long
    rcases result with lower | equal
    · change ¬ 8160 ≤ (s.regs.regs 23#5).toNat at lower
      simp [v, lower, long]
    · change s.regs.regs 23#5 = 8160#64 at equal
      simp [v, equal]

/-- The two capacity checks have the same instruction shape. They first
reject underflow, then compare the remaining capacity with the byte count. -/
inductive CapacityCheck where
  | scratch | output

def CapacityCheck.offset : CapacityCheck → Nat
  | .scratch => 0x48
  | .output => 0x5c

def CapacityCheck.overhead : CapacityCheck → BitVec 12
  | .scratch => 129#12
  | .output => 24#12

def CapacityCheck.pointer : CapacityCheck → Arm64.Reg
  | .scratch => .x21
  | .output => .x22

def CapacityCheck.count : CapacityCheck → Arm64.Reg
  | .scratch => .x25
  | .output => .x23

private def CapacityCheck.availableCode (check : CapacityCheck) : List Arm64.Instr := [
  .ldr .W64 .X64 false .x9 (.Offset check.pointer 0#64),
  .addSubImm .W64 .SUBS .x9 .x9 check.overhead false,
  .bCond .CC (BitVec.ofNat 64 (0x1e4 - (check.offset + 8)))]

private def CapacityCheck.countCode (check : CapacityCheck) : List Arm64.Instr := [
  .addSubShift .W64 .SUBS .xzr .x9 check.count .LSL 0,
  .bCond .CC (BitVec.ofNat 64 (0x1e4 - (check.offset + 16)))]

def capacityAvailable (check : CapacityCheck) (s : Arm64.State) : Arm64.State :=
  let cap := s.mem.read64 (s.readReg64 check.pointer)
  let overhead := check.overhead.zeroExtend 64
  let t := s.writeReg64 .x9 (cap - overhead)
  let flags := (Arm64.AddWithCarry64 cap (~~~overhead) true).2
  let next := if cap.toNat < overhead.toNat then 0x1e4 - check.offset else 12
  (t.setPState flags).setPC (s.pc + BitVec.ofNat 64 next)

def capacityCounted (check : CapacityCheck) (s : Arm64.State) : Arm64.State :=
  let remaining := s.readReg64 .x9
  let count := s.readReg64 check.count
  let flags := (Arm64.AddWithCarry64 remaining (~~~count) true).2
  let next := if remaining.toNat < count.toNat then 0x1e4 - (check.offset + 12) else 8
  (s.setPState flags).setPC (s.pc + BitVec.ofNat 64 next)

theorem expand_capacity_available (check : CapacityCheck) (s : Arm64.State)
    (read : s.mem.canRead (s.readReg64 check.pointer) 8 = true) :
    runRange expand check.offset 3 s = some (capacityAvailable check s) := by
  have decoded : decodeRange expand check.offset 3 = some check.availableCode := by
    cases check <;> decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  have arithmetic (cap overhead : Addr) :
      (Arm64.AddWithCarry64 cap (~~~overhead) true).1 = cap - overhead ∧
        Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 cap (~~~overhead) true).2 =
          decide (cap.toNat < overhead.toNat) := by
    refine ⟨addWithCarry64_sub _ _, ?_⟩
    by_cases short : cap.toNat < overhead.toNat
    · simp [Arm64.ConditionHolds, carry64_sub_ge, short, Nat.not_le.mpr short]
    · simp [Arm64.ConditionHolds, carry64_sub_ge, short, Nat.le_of_not_gt short]
  let scratch := s.mem.read64 (s.regs.regs 21#5)
  let output := s.mem.read64 (s.regs.regs 22#5)
  have scratchCalc :
      (Arm64.AddWithCarry64 scratch 18446744073709551486#64 true).1 = scratch - 129#64 ∧
        Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 scratch 18446744073709551486#64 true).2 =
          decide (scratch.toNat < 129) := arithmetic scratch 129#64
  have outputCalc :
      (Arm64.AddWithCarry64 output 18446744073709551591#64 true).1 = output - 24#64 ∧
        Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 output 18446744073709551591#64 true).2 =
          decide (output.toNat < 24) := arithmetic output 24#64
  cases check
  all_goals
    simp (config := {decide := true}) [CapacityCheck.pointer, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.State.readReg64, Arm64.RegFile.read] at read
    simp (config := {decide := true}) [CapacityCheck.availableCode, CapacityCheck.offset,
      CapacityCheck.overhead, CapacityCheck.pointer, capacityAvailable, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x21,
      Arm64.Reg.x22, Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC, BitVec.add_assoc]
    simp only [read, Bool.true_eq_false, if_false, if_true]
    first | rw [scratchCalc.1, scratchCalc.2] | rw [outputCalc.1, outputCalc.2]
    simp only [scratch, output, decide_eq_true_eq]
    split <;> simp only [BitVec.add_assoc]
    all_goals
      congr 2
      funext i
      by_cases hit : i = 9#5 <;> simp [hit]

theorem expand_capacity_counted (check : CapacityCheck) (s : Arm64.State) :
    runRange expand (check.offset + 12) 2 s = some (capacityCounted check s) := by
  have decoded : decodeRange expand (check.offset + 12) 2 = some check.countCode := by
    cases check <;> decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  have flags (n c : Addr) :
      Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 n (~~~c) true).2 =
        decide (n.toNat < c.toNat) := by
    by_cases short : n.toNat < c.toNat
    · simp [Arm64.ConditionHolds, carry64_sub_ge, short, Nat.not_le.mpr short]
    · simp [Arm64.ConditionHolds, carry64_sub_ge, short, Nat.le_of_not_gt short]
  cases check
  all_goals
    simp (config := {decide := true}) [capacityCounted, CapacityCheck.countCode, CapacityCheck.count,
      CapacityCheck.offset, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, BitVec.add_assoc]
    rw [flags]
    simp only [decide_eq_true_eq]
    split <;> rfl

end Crypto.HKDFSHA256.ARM64
