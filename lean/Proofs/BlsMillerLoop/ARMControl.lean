import Proofs.BlsMillerLoop.ARMCode
import Proofs.BlsMillerLoop.Counters
import Proofs.KzgBitReversal.ARM64BitOps

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded)

theorem shift_effect (s : Arm64.State) :
    runDecoded [testBit] s =
      (s.writeReg64 .x9 (s.readReg64 .x23 >>> ((s.readReg64 .x24).toNat % 64))).advancePC := by
  simp [runDecoded, testBit, Arm64.execInstWithSvc, Arm64.execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shift64]


theorem multiply_guard (s : Arm64.State) (bounded : (s.readReg64 .x24).toNat < 64) :
    (runDecoded [testBit, skip] s).pc =
      s.pc + if (s.readReg64 .x23).getLsbD (s.readReg64 .x24).toNat then 8#64 else 92#64 := by
  change (runDecoded [skip] (runDecoded [testBit] s)).pc = _
  rw [shift_effect, Nat.mod_eq_of_lt bounded]
  simp (config := {decide := true}) [runDecoded, skip, Arm64.execInstWithSvc,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]
  split <;> simp_all

set_option maxRecDepth 12000 in
private theorem latch_flags : ∀ counter : Fin 64,
    Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (BitVec.ofNat 64 counter.val) (~~~(1#64)) true).2 =
      decide (BitVec.ofNat 64 counter.val ≠ 0#64) := by
  decide +kernel

def latch : List Arm64.Instr := [finishBit, .bCond .GE (-220#64)]

theorem latch_control (s : Arm64.State) (bounded : (s.readReg64 .x24).toNat < 64) :
    let next := runDecoded latch s
    next.readReg64 .x24 = s.readReg64 .x24 - 1#64 ∧
    next.pc = s.pc + if s.readReg64 .x24 = 0#64 then 8#64 else -216#64 := by
  let n := s.readReg64 .x24
  let flags := (Arm64.AddWithCarry64 n (~~~(1#64)) true).2
  let after := ((s.writeReg64 .x24 (n - 1#64)).setPState flags).advancePC
  have step : Arm64.execInstWithSvc Arm64.noSyscalls finishBit s = after := by
    change ((s.writeReg64 .x24 (Arm64.AddWithCarry64 n (~~~(1#64)) true).1).setPState flags).advancePC = _
    rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  have condition : Arm64.ConditionHolds .GE after.pstate = decide (n ≠ 0#64) := by
    simpa only [BitVec.ofNat_toNat] using latch_flags ⟨n.toNat, bounded⟩
  have run : runDecoded latch s = Arm64.execInstWithSvc Arm64.noSyscalls (.bCond .GE (-220#64)) after := by
    change Arm64.execInstWithSvc Arm64.noSyscalls (.bCond .GE (-220#64))
      (Arm64.execInstWithSvc Arm64.noSyscalls finishBit s) = _
    rw [step]
  dsimp only
  rw [run]
  change ((if Arm64.ConditionHolds .GE after.pstate then after.setPC (after.pc + (-220#64))
      else after.advancePC).readReg64 .x24 = _) ∧
    ((if Arm64.ConditionHolds .GE after.pstate then after.setPC (after.pc + (-220#64))
      else after.advancePC).pc = _)
  rw [condition]
  change _ = n - 1#64 ∧ _ = s.pc + if n = 0#64 then 8#64 else -216#64
  by_cases zero : n = 0#64 <;>
    simp (config := {decide := true}) [zero, after, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, BitVec.add_assoc]


theorem select_add (s : Arm64.State) {i : Nat} (hi : i ≤ 62)
    (x : s.readReg64 .x23 = parameter) (idx : s.readReg64 .x24 = BitVec.ofNat 64 i) :
    (runDecoded [testBit,skip] s).pc = s.pc + if bit i then 8#64 else 92#64 := by
  have count := (congrArg BitVec.toNat idx).trans (index_word hi)
  rw [multiply_guard _ (by rw [count];omega),count,x,parameter_bit hi]

#print axioms shift_effect
#print axioms multiply_guard
#print axioms latch_control
#print axioms select_add

end Crypto.BlsMillerLoop.ARM64
