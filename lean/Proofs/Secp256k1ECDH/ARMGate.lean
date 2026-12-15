import Proofs.Secp256k1ECDH.ARMGatePrepare

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64 trace_read_reg_set_pc)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs modulusLimbs compareModulus compare_effect)
open Crypto.BlsSecretKey.ARM64 (Reads)

set_option maxRecDepth 15000
set_option maxHeartbeats 4600000

theorem gate_selected (s : State) :
    runDecoded [selectGate] s =
      (s.writeReg64 .x6 (if s.pstate.c then 0 else s.readReg64 .x6)).setPC (s.pc + 4#64) := by
  cases carry : s.pstate.c <;> simp (config := {decide := true})
    [selectGate, runDecoded, execInstWithSvc, execCondSelect, ConditionHolds,
      State.advancePC, State.setPC, State.readReg64, State.readReg, State.writeReg64, State.writeReg, carry]

theorem gate_branched (s : State) :
    runDecoded [rejectGate] s =
      s.setPC (s.pc + if s.readReg64 .x6 = 0#64 then 104#64 else 4#64) := by
  by_cases h : s.readReg64 .x6 = 0#64
  · have read : s.readReg .W64 .x6 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [rejectGate, runDecoded, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x6 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [rejectGate, runDecoded, execInstWithSvc, read, h, State.advancePC, State.setPC]

structure Tested (s t : State) : Prop where
  pc : t.pc = s.pc + (if valid (limbs s).value then 52#64 else 152#64)
  status : t.readReg64 .x0 = 4#64
  memory : t.mem = s.mem
  scalar : limbs t = limbs s
  stack : t.sp = s.sp
  live : t.status = s.status
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20

attribute [local irreducible] runDecoded

set_option maxHeartbeats 750000 in
theorem test_scalar (s : State) (readable : Reads s.mem (orderAt s))
    (orderValue : readLimbs s.mem (orderAt s) = orderWords) :
    Tested s (runDecoded gate s) := by
  let first := runDecoded prepareGate s
  let second := runDecoded compareModulus first
  let check := runDecoded [selectGate] second
  have prep : Prepared s first := gate_prepared s readable
  have cmp : Crypto.P256.PointLoad.ARM64.Comparison first second := compare_effect first
  have held : second.regs = first.regs := cmp.registers
  have recent : second.pc = s.pc + 44#64 := by rw [cmp.pc, prep.pc, BitVec.add_assoc]; rfl
  have flag : second.pstate.c = !(Crypto.P256.ModAdd.subLimbs (limbs s) orderWords).2 := by
    rw [cmp.carry, prep.scalar, prep.orderWords, orderValue]
  have word : second.readReg64 .x6 = limbOr (limbs s) := by
    have same : second.readReg64 .x6 = first.readReg64 .x6 := by simp only [State.readReg64, held]
    exact same.trans prep.combined
  have branch : runDecoded gate s = runDecoded [rejectGate] check := by
    change runDecoded ((prepareGate ++ compareModulus) ++ ([selectGate] ++ [rejectGate])) s = _
    simp only [run_append, check, second, first]
  have selected : check = (second.writeReg64 .x6
      (if second.pstate.c then 0 else second.readReg64 .x6)).setPC (second.pc + 4#64) := gate_selected _
  have checkedValue : check.readReg64 .x6 = if second.pstate.c then 0 else second.readReg64 .x6 := by
    rw [selected, trace_read_reg_set_pc]
    exact (trace_read_write_reg64 _ .x6 _ 6#5 (by decide)).trans (if_pos rfl)
  have zero : check.readReg64 .x6 = 0#64 ↔ valid (limbs s).value = false := by
    rw [checkedValue, flag, word, ← accept_limbs]
    cases (Crypto.P256.ModAdd.subLimbs (limbs s) orderWords).2 <;> simp
  have nextPC : check.pc = s.pc + 48#64 := by
    rw [selected]
    change second.pc + 4#64 = _
    rw [recent, BitVec.add_assoc]
    rfl
  have kept (i : BitVec 5) (nonzero : i ≠ 31#5) (away : i ≠ 6#5) :
      check.readReg64 (.gpr i) = first.readReg64 (.gpr i) := by
    rw [selected, trace_read_reg_set_pc, trace_read_write_reg64 _ .x6 _ i nonzero]
    have distinct : Reg.x6 ≠ .gpr i := fun h => away (Reg.gpr.inj h).symm
    rw [if_neg distinct]
    simp only [State.readReg64, held]
  have words : limbs check = limbs first := by
    unfold limbs
    rw [show check.readReg64 .x9 = first.readReg64 .x9 from kept 9 (by decide) (by decide),
      show check.readReg64 .x10 = first.readReg64 .x10 from kept 10 (by decide) (by decide),
      show check.readReg64 .x11 = first.readReg64 .x11 from kept 11 (by decide) (by decide),
      show check.readReg64 .x12 = first.readReg64 .x12 from kept 12 (by decide) (by decide)]
  have outPC : (check.setPC (check.pc + if check.readReg64 .x6 = 0#64 then 104#64 else 4#64)).pc =
      s.pc + (if valid (limbs s).value then 52#64 else 152#64) := by
    change check.pc + (if check.readReg64 .x6 = 0#64 then 104#64 else 4#64) = _
    rw [nextPC]
    cases accepted : valid (limbs s).value
    · rw [if_pos (zero.mpr accepted), BitVec.add_assoc]
      rfl
    · have nz : check.readReg64 .x6 ≠ 0#64 := fun h => by simpa [accepted] using zero.mp h
      rw [if_neg nz, BitVec.add_assoc]
      rfl
  rw [branch, gate_branched]
  refine ⟨outPC, (kept 0 (by decide) (by decide)).trans prep.status, ?_, words.trans prep.scalar, ?_, ?_,
    (kept 19 (by decide) (by decide)).trans prep.input, (kept 20 (by decide) (by decide)).trans prep.output⟩
  · change check.mem = s.mem
    rw [selected]
    exact cmp.memory.trans prep.memory
  · change check.sp = s.sp
    rw [selected]
    exact cmp.stack.trans prep.stack
  · change check.status = s.status
    rw [selected]
    exact cmp.status.trans prep.live

end Crypto.Secp256k1.ECDH.ARM64
