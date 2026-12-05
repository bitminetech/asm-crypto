import Proofs.BlsFpPow.X86TablePointers

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def incrementCursor : Instr := ⟨.bin .add .q (.reg .r13) (.imm 48#64), 4⟩
def incrementIndex : Instr := ⟨.bin .add .q (.reg .r12) (.imm 1#64), 4⟩
def compareLimit : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm 16#64), 4⟩
def branchTable : Instr := ⟨.jcc .b (-31#64), 2⟩
def tableLatch : List Instr := [incrementCursor, incrementIndex, compareLimit, branchTable]

set_option maxRecDepth 16000 in
theorem table_latch_bytes : checkedFragment 204 tableLatch = true := by decide +kernel

private theorem table_continue (i : Fin 16) (flags : Flags) :
    Cc.b.eval (Flags.sub .q (BitVec.ofNat 64 i.val + 1#64) 16#64 flags) = decide (i.val + 1 < 16) := by
  have exactFlag : ∀ i : Fin 16,
      (Value.trunc .q (BitVec.ofNat 64 i.val + 1#64)).ult (Value.trunc .q 16#64) = decide (i.val + 1 < 16) := by
    decide +kernel
  change (Value.trunc .q (BitVec.ofNat 64 i.val + 1#64)).ult (Value.trunc .q 16#64) = _
  exact exactFlag i

structure TableLatchResult (s t : Cpu) (index : Nat) : Prop where
  cursor : t.regs.get .r13 = s.regs.get .r13 + 48#64
  count : t.regs.get .r12 = s.regs.get .r12 + 1#64
  pc : t.rip = s.rip + 14#64 + (if index + 1 < 16 then -31#64 else 0#64)
  other : ∀ r, r ≠ .r12 → r ≠ .r13 → t.regs.get r = s.regs.get r
  live : t.ms = none
  memory : t.mem = s.mem

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem table_latch_effect (s : Cpu) (i : Fin 16) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 14#64 - 31#64) = true) :
    TableLatchResult s (execute tableLatch s) i.val := by
  let cursor := step incrementCursor s
  let ready := step incrementIndex cursor
  let tested := step compareLimit ready
  have moved : cursor = {s with
    regs := s.regs.set .r13 (s.regs.get .r13 + 48#64)
    flags := Flags.add .q (s.regs.get .r13) 48#64 s.flags
    rip := s.rip + 4#64} := by
    simp [cursor, incrementCursor, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Value.trunc_q, Value.writeView_q, Flags.addResult]
  have cursorLive : cursor.ms = none := (congrArg Cpu.ms moved).trans live
  have counted : ready = {cursor with
    regs := cursor.regs.set .r12 (cursor.regs.get .r12 + 1#64)
    flags := Flags.add .q (cursor.regs.get .r12) 1#64 cursor.flags
    rip := cursor.rip + 4#64} := by
    simp [ready, incrementIndex, step, Cpu.stopped, cursorLive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Value.trunc_q, Value.writeView_q, Flags.addResult]
  have readyLive : ready.ms = none := (congrArg Cpu.ms counted).trans cursorLive
  have compared : tested = {ready with
    flags := Flags.sub .q (ready.regs.get .r12) 16#64 ready.flags
    rip := ready.rip + 4#64} := by
    simp [tested, compareLimit, step, Cpu.stopped, readyLive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q]
  have flags : Cc.b.eval tested.flags = decide (i.val + 1 < 16) := by
    rw [compared]
    change Cc.b.eval (Flags.sub .q (ready.regs.get .r12) 16#64 ready.flags) = _
    have counter : ready.regs.get .r12 = BitVec.ofNat 64 i.val + 1#64 := by
      rw [counted, moved]
      simp [Regs.get_set_same, Regs.get_set_ne, index]
    rw [counter]
    exact table_continue i ready.flags
  have testLive : tested.ms = none := (congrArg Cpu.ms compared).trans readyLive
  have pc : tested.rip = s.rip + 12#64 := by
    rw [compared, counted, moved]
    change s.rip + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc]
    rfl
  change TableLatchResult s (step branchTable tested) i.val
  rw [branchTable, step_jcc _ _ testLive (by intro _; simpa [pc, BitVec.add_assoc, BitVec.sub_eq_add_neg] using target), flags]
  by_cases more : i.val + 1 < 16 <;> constructor <;>
    simp (config := {decide := true}) [more, pc, compared, counted, moved, live, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  all_goals
    intro reg indexReg cursorReg
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm indexReg), Regs.get_set_ne _ _ _ _ (Ne.symm cursorReg)]

end Crypto.BlsFpPow.X86_64
