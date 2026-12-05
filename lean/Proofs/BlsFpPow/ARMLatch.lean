import Proofs.BlsFpPow.ARMTable

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.X25519.Mul.ARM64 (movz)

structure TablePosition (s : State) (i : Nat) : Prop where
  index : s.readReg64 .x22 = BitVec.ofNat 64 i
  cursor : s.readReg64 .x23 = tableAt s.sp i

theorem begin_table (s : State) :
    let out := runDecoded tableInit s
    TablePosition out 2 ∧ out.pc = s.pc + 8#64 ∧ out.sp = s.sp ∧
      out.mem = s.mem ∧ out.status = s.status := by
  refine ⟨⟨rfl, ?_⟩, ?_, rfl, rfl, rfl⟩
  · change (AddWithCarry64 s.sp 144#64 false).1 = s.sp + 144#64
    exact addWithCarry64_add _ _
  · change s.pc + 4#64 + 4#64 = _
    bv_omega

private theorem table_upper : ∀ i : Fin 16,
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 i.val + 1#64) (~~~16#64) true).2 =
      decide (i.val + 1 < 16) := by decide +kernel

structure TableAdvanced (s t : State) (i : Nat) : Prop where
  position : TablePosition t (i + 1)
  pc : t.pc = (if i + 1 < 16 then s.pc - 16#64 else s.pc + 16#64)
  stack : t.sp = s.sp
  status : t.status = s.status
  memory : t.mem = s.mem

theorem move_table (s : State) (i : Fin 16) (cursor : TablePosition s i.val) :
    TableAdvanced s (runDecoded tableUpdate s) i.val := by
  let moved := ((s.writeReg64 .x23 (s.readReg64 .x23 + 48#64)).writeReg64 .x22
    (s.readReg64 .x22 + 1#64)).setPC (s.pc + 8#64)
  let compared := (moved.setPState (AddWithCarry64 (moved.readReg64 .x22) (~~~16#64) true).2).advancePC
  have arithmetic : runDecoded tableUpdate s = execute (.bCond .CC (-28#64)) compared := by
    simp (config := {decide := true}) [tableUpdate, moved, compared, runDecoded, execute, addImm,
      execInstWithSvc, execAddSubImm, evalAddSub, State.advancePC, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write,
      Reg.x22, Reg.x23, Reg.xzr, addWithCarry64_add, BitVec.add_assoc]
  have movedIndex : moved.readReg64 .x22 = s.readReg64 .x22 + 1#64 := by
    simp (config := {decide := true}) [moved, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x22, Reg.x23]
  have movedCursor : moved.readReg64 .x23 = s.readReg64 .x23 + 48#64 := by
    simp (config := {decide := true}) [moved, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x22, Reg.x23]
  have condition : ConditionHolds .CC compared.pstate = decide (i.val + 1 < 16) := by
    change ConditionHolds .CC (AddWithCarry64 (moved.readReg64 .x22) (~~~16#64) true).2 = _
    rw [movedIndex, cursor.index]
    exact table_upper i
  have branch : execute (.bCond .CC (-28#64)) compared =
      if i.val + 1 < 16 then compared.setPC (compared.pc - 28#64) else compared.advancePC := by
    change (if ConditionHolds .CC compared.pstate then compared.setPC (compared.pc + (-28#64)) else compared.advancePC) = _
    rw [condition, BitVec.sub_eq_add_neg]
    by_cases stays : i.val + 1 < 16 <;> simp [stays]
  have newIndex : moved.readReg64 .x22 = BitVec.ofNat 64 (i.val + 1) := by
    rw [movedIndex, cursor.index, BitVec.ofNat_add]
  have newCursor : moved.readReg64 .x23 = tableAt s.sp (i.val + 1) := by
    rw [movedCursor, cursor.cursor, table_next]
  rw [arithmetic, branch]
  by_cases stays : i.val + 1 < 16
  · rw [if_pos stays]
    refine ⟨⟨newIndex, newCursor⟩, ?_, rfl, rfl, rfl⟩
    rw [if_pos stays]
    change s.pc + 8#64 + 4#64 - 28#64 = _
    bv_omega
  · rw [if_neg stays]
    refine ⟨⟨newIndex, newCursor⟩, ?_, rfl, rfl, rfl⟩
    rw [if_neg stays]
    change s.pc + 8#64 + 4#64 + 4#64 = _
    bv_omega

end Crypto.BlsFpPow.ARM64
