import Proofs.AES128CTR.RISCV64MixFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

def selectMixColumns (s : CPU) : CPU :=
  let gated := (mixColumnGate 0x70#64).step s
  if mixColumnsEnabled s then runDecoded mixColumnCode gated else gated

def MixArgument (r : Reg) : Prop := r = 1#5 ∨ r = 2#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5

private theorem arguments_survive_rows (r : Reg) (h : MixArgument r) : RVRowRegister r ∧ r ≠ 5#5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> unfold RVRowRegister keptShiftRegister keptRotateRegister <;> decide

private theorem arguments_survive_columns (r : Reg) (h : MixArgument r) : keepsMixColumnRegister r := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> unfold keepsMixColumnRegister <;> decide

theorem arguments_survive_key (r : Reg) (h : MixArgument r) : mixKeyRegisters r := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> unfold mixKeyRegisters <;> decide

theorem mix_column_selection_effect (s : CPU) :
    let out := selectMixColumns s
    mixPlanes out 10#5 =
      (if mixColumnsEnabled s then xorPlanes (mixPlanes s 2#5) (timesX (mixPlanes s 10#5)) else mixPlanes s 10#5) ∧
    (∀ r, MixArgument r → out.reg r = s.reg r) ∧ out.pc = s.pc + 112#64 ∧
    (∀ p, 64 ≤ (p - s.reg 10#5).toNat → out.mem.cells p = s.mem.cells p) := by
  let gated := (mixColumnGate 0x70#64).step s
  have gate := mix_column_gate_effect s 0x70#64
  have stable (r : Reg) : gated.reg r = s.reg r := by rw [show gated = _ from gate]; rfl
  have memory : gated.mem = s.mem := by rw [show gated = _ from gate]
  have pc : gated.pc = s.pc + if s.reg 12#5 = 0#64 then 112#64 else 2#64 := congrArg CPU.pc gate
  have dat : mixPlanes gated 10#5 = mixPlanes s 10#5 := by unfold mixPlanes; rw [memory, stable]
  have scratch : mixPlanes gated 2#5 = mixPlanes s 2#5 := by unfold mixPlanes; rw [memory, stable]
  dsimp only [selectMixColumns]
  by_cases enabled : mixColumnsEnabled s = true
  · have nonzero : s.reg 12#5 ≠ 0#64 := by
      intro zero
      simp [mixColumnsEnabled, zero] at enabled
    rw [if_pos enabled, if_pos enabled]
    obtain ⟨values, regs, cursor, outside⟩ := mix_columns_effect gated
    refine ⟨?_, fun r h => (regs r (arguments_survive_columns r h)).trans (stable r), ?_, ?_⟩
    · rw [values, dat, scratch]
    · rw [cursor, pc, if_neg nonzero, BitVec.add_assoc]
      rfl
    · intro p outsideData
      rw [outside p (by rw [stable]; exact outsideData), memory]
  · have zero : s.reg 12#5 = 0#64 := by
      by_contra nonzero
      apply enabled
      simp [mixColumnsEnabled, nonzero]
    rw [if_neg enabled, if_neg enabled]
    exact ⟨dat, fun r _ => stable r, by rw [pc, if_pos zero], fun p _ => congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) memory⟩

def mixBeforeKey (s : CPU) : CPU := mixKeyReset.step (selectMixColumns (runMixRows s 8))

structure MixBeforeKeyProgress (s out : CPU) : Prop where
  data : mixPlanes out 10#5 =
    (if mixColumnsEnabled s then mixColumns (fun i => shiftRowsPlane (mixPlanes s 10#5 i))
      else fun i => shiftRowsPlane (mixPlanes s 10#5 i))
  regs : ∀ r, MixArgument r → out.reg r = s.reg r
  count : out.reg 5#5 = 0#64
  pc : out.pc = s.pc + 0x112#64
  outside : ∀ p, OutsideMixWrites s p → out.mem.cells p = s.mem.cells p

attribute [local irreducible] runMixRows selectMixColumns

set_option maxRecDepth 8192 in
theorem mix_before_key_effect (s : CPU) (initial : s.reg 5#5 = 0#64) (masks : MixMasks s)
    (apart : mixColumnsEnabled s = true → MixPlaneSeparation (s.reg 10#5) (s.reg 2#5)) :
    MixBeforeKeyProgress s (mixBeforeKey s) := by
  let rows := runMixRows s 8
  let selected := selectMixColumns rows
  have done := mix_rows_effect s 8 (by decide) initial masks apart
  have rowArgs (r : Reg) (h : MixArgument r) : rows.reg r = s.reg r :=
    done.regs r (arguments_survive_rows r h).1 (arguments_survive_rows r h).2
  have mode : mixColumnsEnabled rows = mixColumnsEnabled s := by
    unfold mixColumnsEnabled
    rw [rowArgs 12#5 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have values : mixPlanes rows 10#5 = fun i => rowDataValue (mixColumnsEnabled s) (mixPlanes s 10#5 i) := by
    funext i
    rw [show mixPlanes rows 10#5 i = _ from done.data i, if_pos i.isLt]
  have scratch (enabled : mixColumnsEnabled s = true) :
      mixPlanes rows 2#5 = fun i => rowScratchValue (mixPlanes s 10#5 i) := by
    funext i
    rw [show mixPlanes rows 2#5 i = _ from done.scratch enabled i, if_pos i.isLt]
  obtain ⟨output, kept, cursor, frame⟩ := mix_column_selection_effect rows
  have reset : mixBeforeKey s = (selected.advance 2).put 5#5 0#64 := mix_key_reset_effect selected
  have resetRegs (r : Reg) (h : MixArgument r) : (mixBeforeKey s).reg r = selected.reg r := by
    rw [reset]
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have memory : (mixBeforeKey s).mem = selected.mem := by rw [reset]; rfl
  have result : mixPlanes (mixBeforeKey s) 10#5 = mixPlanes selected 10#5 := by
    unfold mixPlanes
    rw [memory, resetRegs 10#5 (Or.inr (Or.inr (Or.inl rfl)))]
  have beforePC : rows.pc = s.pc + 0xa0#64 := done.pc
  refine ⟨?_, fun r h => (resetRegs r h).trans ((kept r h).trans (rowArgs r h)), ?_, ?_, ?_⟩
  · rw [result, show mixPlanes selected 10#5 = _ from output, mode, values]
    by_cases enabled : mixColumnsEnabled s = true
    · rw [if_pos enabled, if_pos enabled, enabled, scratch enabled, mix_rows_columns_ref]
    · rw [if_neg enabled, if_neg enabled]
      have disabled : mixColumnsEnabled s = false := Bool.eq_false_of_not_eq_true enabled
      simp [disabled, rowDataValue]
  · rw [reset]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · have resetPC : (mixBeforeKey s).pc = selected.pc + 2#64 := congrArg CPU.pc reset
    rw [resetPC, show selected.pc = _ from cursor, beforePC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro p outside
    rw [memory]
    exact (frame p (by rw [rowArgs 10#5 (Or.inr (Or.inr (Or.inl rfl)))]; exact outside.data)).trans (done.frame p outside)

end Crypto.AES128CTR.RISCV64
