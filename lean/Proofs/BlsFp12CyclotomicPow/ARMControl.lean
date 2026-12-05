import Proofs.BlsFp12CyclotomicPow.ARMCode
import Proofs.BlsFp12CyclotomicPow.BitScan
import Proofs.KzgBitReversal.ARM64BitOps

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported (runDecoded)

theorem positive_effect (s : Arm64.State) :
    runDecoded [positive] s =
      if s.readReg64 .x21 = 0#64 then s.advancePC else s.setPC (s.pc + 204#64) := by
  by_cases nonzero : s.readReg64 .x21 = 0#64 <;>
    simp [runDecoded, positive, Arm64.execInstWithSvc, Arm64.State.readReg, nonzero]

theorem shift_effect (s : Arm64.State) :
    runDecoded [testBit] s =
      (s.writeReg64 .x9 (s.readReg64 .x21 >>> ((s.readReg64 .x22).toNat % 64))).advancePC := by
  simp [runDecoded, testBit, Arm64.execInstWithSvc, Arm64.execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shift64]

def skipMultiply : Arm64.Instr := .tbz .W32 false .x9 0 20#64

theorem multiply_guard (s : Arm64.State) (bounded : (s.readReg64 .x22).toNat < 64) :
    (runDecoded [testBit, skipMultiply] s).pc =
      s.pc + if (s.readReg64 .x21).getLsbD (s.readReg64 .x22).toNat then 8#64 else 24#64 := by
  change (runDecoded [skipMultiply] (runDecoded [testBit] s)).pc = _
  rw [shift_effect, Nat.mod_eq_of_lt bounded]
  simp (config := {decide := true}) [runDecoded, skipMultiply, Arm64.execInstWithSvc,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]
  split <;> simp_all

set_option maxRecDepth 12000 in
private theorem latch_flags : ∀ counter : Fin 64,
    Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (BitVec.ofNat 64 counter.val) (~~~(1#64)) true).2 =
      decide (BitVec.ofNat 64 counter.val ≠ 0#64) := by
  decide +kernel

def latch : List Arm64.Instr := [decrement, .bCond .GE (-40#64)]

theorem latch_control (s : Arm64.State) (bounded : (s.readReg64 .x22).toNat < 64) :
    let next := runDecoded latch s
    next.readReg64 .x22 = s.readReg64 .x22 - 1#64 ∧
    next.pc = s.pc + if s.readReg64 .x22 = 0#64 then 8#64 else -36#64 := by
  let n := s.readReg64 .x22
  let flags := (Arm64.AddWithCarry64 n (~~~(1#64)) true).2
  let after := ((s.writeReg64 .x22 (n - 1#64)).setPState flags).advancePC
  have step : Arm64.execInstWithSvc Arm64.noSyscalls decrement s = after := by
    change ((s.writeReg64 .x22 (Arm64.AddWithCarry64 n (~~~(1#64)) true).1).setPState flags).advancePC = _
    rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  have condition : Arm64.ConditionHolds .GE after.pstate = decide (n ≠ 0#64) := by
    simpa only [BitVec.ofNat_toNat] using latch_flags ⟨n.toNat, bounded⟩
  have run : runDecoded latch s = Arm64.execInstWithSvc Arm64.noSyscalls (.bCond .GE (-40#64)) after := by
    change Arm64.execInstWithSvc Arm64.noSyscalls (.bCond .GE (-40#64))
      (Arm64.execInstWithSvc Arm64.noSyscalls decrement s) = _
    rw [step]
  dsimp only
  rw [run]
  change ((if Arm64.ConditionHolds .GE after.pstate then after.setPC (after.pc + (-40#64))
      else after.advancePC).readReg64 .x22 = _) ∧
    ((if Arm64.ConditionHolds .GE after.pstate then after.setPC (after.pc + (-40#64))
      else after.advancePC).pc = _)
  rw [condition]
  change _ = n - 1#64 ∧ _ = s.pc + if n = 0#64 then 8#64 else -36#64
  by_cases zero : n = 0#64 <;>
    simp (config := {decide := true}) [zero, after, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 12000 in
private theorem initial_flags : ∀ count : Fin 64,
    Arm64.ConditionHolds .LT (Arm64.AddWithCarry64 62#64 (~~~(BitVec.ofNat 64 count.val)) true).2 =
      decide (count.val = 63) := by
  decide +kernel

def seek : List Arm64.Instr := scanInit ++ [.bCond .LT 48#64]

theorem seek_effect (s : Arm64.State) (nonzero : s.readReg64 .x21 ≠ 0#64) :
    let exponent := s.readReg64 .x21
    let out := runDecoded seek s
    out.pc = s.pc + (if topBit exponent = 0 then 60#64 else 16#64) ∧
    out.readReg64 .x22 = BitVec.ofNat 64 (topBit exponent) - 1#64 := by
  let exponent := s.readReg64 .x21
  let n := exponent.clz
  have clz64 : BitVec.ofNat 64 (Arm64.countLeadingZeros exponent) = n :=
    Crypto.KzgBitReversal.ARM64.ofNat_countLeadingZeros64 exponent
  have nRange : n.toNat < 64 := clz_in_word exponent nonzero
  have top : 63 - n.toNat = topBit exponent := clz_top exponent nonzero
  have counter : 62#64 - n = BitVec.ofNat 64 (topBit exponent) - 1#64 := by
    rw [← top]
    have upper : n.toNat ≤ 63 := by omega
    have word : BitVec.ofNat 64 (63 - n.toNat) = 63#64 - n := by
      rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 63 n.toNat n.isLt upper, BitVec.ofNat_toNat]
      rfl
    rw [word]
    bv_omega
  have flags : Arm64.ConditionHolds .LT (Arm64.AddWithCarry64 62#64 (~~~n) true).2 =
      decide (n.toNat = 63) := by
    simpa only [BitVec.ofNat_toNat] using initial_flags ⟨n.toNat, nRange⟩
  have guard : (n.toNat = 63) ↔ topBit exponent = 0 := by omega
  let before := runDecoded (scanInit.take 2) s
  have first : before =
      ((s.writeReg64 .x22 n).advancePC.writeReg64 .x9 62#64).advancePC := by
    simp [before, scanInit, runDecoded, Arm64.execInstWithSvc, Arm64.execDataProc1, Arm64.execMoveWide,
      Arm64.State.readReg, Arm64.State.writeReg, clz64, exponent]
  have state9 : before.readReg64 .x9 = 62#64 := by rw [first]; rfl
  have state22 : before.readReg64 .x22 = n := by rw [first]; rfl
  have pc : before.pc = s.pc + 8#64 := by rw [first]; change s.pc + 4#64 + 4#64 = _; rw [BitVec.add_assoc]; rfl
  let arithmetic := Arm64.AddWithCarry64 62#64 (~~~n) true
  let after := ((before.writeReg64 .x22 arithmetic.1).setPState arithmetic.2).advancePC
  have finish : runDecoded seek s =
      if Arm64.ConditionHolds .LT arithmetic.2 then after.setPC (after.pc + 48#64)
      else after.advancePC := by
    change runDecoded [.addSubShift .W64 .SUBS .x22 .x9 .x22 .LSL 0, .bCond .LT 48#64] before = _
    simp [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, state9, state22,
      after, arithmetic]
  have result : arithmetic.1 = BitVec.ofNat 64 (topBit exponent) - 1#64 :=
    (Crypto.ARM64.Imported.addWithCarry64_sub 62#64 n).trans counter
  dsimp only
  rw [finish, flags]
  change _ = s.pc + (if topBit exponent = 0 then 60#64 else 16#64) ∧
    _ = BitVec.ofNat 64 (topBit exponent) - 1#64
  simp only [guard, decide_eq_true_eq]
  by_cases zero : topBit exponent = 0 <;>
    simp (config := {decide := true}) [zero, after, result, pc, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPState,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.ARM64
