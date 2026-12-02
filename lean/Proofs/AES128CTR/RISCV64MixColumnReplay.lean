import Proofs.AES128CTR.RISCV64MixBeforeKey
import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64MixRowReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.Poly1305.RISCV64 (PublicFlow)

open Crypto.RISCV64 (CPU Access)

private def address (base : BitVec 64) (off : Nat) : BitVec 64 :=
  CtrRoutine.mix.address base + BitVec.ofNat 64 off

private theorem address_plus (base : BitVec 64) (off width : Nat) :
    address base off + BitVec.ofNat 64 width = address base (off + width) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem mix_column_fragments_checked :
    checkFragment .mix 0x196 [mixColumnGate 0x70#64] = true ∧
    checkFragment .mix 0x198 mixColumnCode = true ∧
    checkFragment .mix 0x206 [mixKeyReset] = true := by
  decide +kernel

structure MixColumnPermissions (s : CPU) : Prop where
  dataRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 10#5) i) .double).permitted s.mem = true
  dataWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (s.reg 10#5) i) .double).permitted s.mem = true
  scratchRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 2#5) i) .double).permitted s.mem = true

private def columnOperands : List DataOperand :=
  (List.finRange 8).flatMap fun i =>
    let off := BitVec.ofNat 64 (8 * i.val)
    [⟨false, 10#5, off, .double⟩, ⟨true, 10#5, off, .double⟩, ⟨false, 2#5, off, .double⟩]

set_option maxRecDepth 8192 in
private theorem column_data (s : CPU) (allowed : MixColumnPermissions s) : DataGrants mixColumnCode s := by
  apply DataGrants.of_fixed_operands _ _ [10#5, 2#5] (FixedOperands.of_check (by decide +kernel))
  intro op hit operand shape
  have found := List.mem_filterMap.mpr ⟨op, hit, shape⟩
  have covered : (mixColumnCode.filterMap Op.memoryOperand).all (fun a => decide (a ∈ columnOperands)) = true := by decide +kernel
  have member := of_decide_eq_true (List.all_eq_true.mp covered operand found)
  obtain ⟨i, _, access⟩ := List.mem_flatMap.mp (show operand ∈ columnOperands from member)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at access
  rcases access with rfl | rfl | rfl
  · exact allowed.dataRead i
  · exact allowed.dataWrite i
  · exact allowed.scratchRead i

private theorem run_gate (s : CPU) : runDecoded [mixColumnGate 0x70#64] s = (mixColumnGate 0x70#64).step s := rfl

def mixColumnsEvents (s : CPU) : List (List Access) :=
  let gate := mixColumnGate 0x70#64
  observations [gate] s ++ if mixColumnsEnabled s then observations mixColumnCode (gate.step s) else []

attribute [local irreducible] runDecoded selectMixColumns

set_option maxRecDepth 8192 in
theorem mix_columns_observed (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0x196)
    (access : mixColumnsEnabled s = true → MixColumnPermissions s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (mixColumnsEvents s) (selectMixColumns s) ∧ (mixColumnsEvents s).length ≤ 36 := by
  let gated := (mixColumnGate 0x70#64).step s
  have front := fragment_observed mix_column_fragments_checked.1 pc code entry
    (DataGrants.no_memory _ _ (by decide +kernel))
  rw [run_gate] at front
  unfold selectMixColumns
  by_cases take : mixColumnsEnabled s = true
  · rw [if_pos take]
    have enabled : s.reg 12#5 ≠ 0#64 := by intro h; simp [mixColumnsEnabled, h] at take
    have shape := mix_column_gate_effect s 0x70#64
    have cursor : gated.pc = address base 0x198 := by
      rw [congrArg CPU.pc shape, if_neg enabled, pc, address_plus base 0x196 2]
    have mem : gated.mem = s.mem := by rw [show gated = _ from shape]
    have regs (r : Crypto.RISCV64.Reg) : gated.reg r = s.reg r := by rw [show gated = _ from shape]; rfl
    have grants : MixColumnPermissions gated := by
      obtain ⟨read, write, scratch⟩ := access take
      refine ⟨?_, ?_, ?_⟩ <;> intro i
      · rw [mem, regs]; exact read i
      · rw [mem, regs]; exact write i
      · rw [mem, regs]; exact scratch i
    have ran := fragment_observed mix_column_fragments_checked.2.1 cursor
      (front.keeps_code code) (front.keeps_exec entry) (column_data gated grants)
    rw [mixColumnsEvents, if_pos take]
    refine ⟨front.append ran, ?_⟩
    simp only [List.length_append, observations_length, List.length_singleton, show mixColumnCode.length = 35 by decide +kernel]
    decide
  · rw [if_neg take, mixColumnsEvents, if_neg take, List.append_nil]
    exact ⟨front, by rw [observations_length]; decide⟩

theorem mix_columns_native (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0x196)
    (access : mixColumnsEnabled s = true → MixColumnPermissions s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (selectMixColumns s) ∧ events.length ≤ 36 :=
  ⟨_, mix_columns_observed base s pc access code entry⟩

theorem mix_columns_public_trace {s t : CPU} (same : PublicFlow mixPublicRegisters s t) :
    mixColumnsEvents s = mixColumnsEvents t ∧ PublicFlow mixPublicRegisters (selectMixColumns s) (selectMixColumns t) := by
  have test := public_fragment (ops := [mixColumnGate 0x70#64]) (selected := mixPublicRegisters) (by decide +kernel) same
  have branch := test.2
  rw [run_gate, run_gate] at branch
  have decision : mixColumnsEnabled s = mixColumnsEnabled t := by
    unfold mixColumnsEnabled
    rw [same.regs 12#5 (by simp [mixPublicRegisters])]
  by_cases executeS : mixColumnsEnabled s = true
  · have executeT := decision.symm.trans executeS
    have cols := public_fragment (ops := mixColumnCode) (selected := mixPublicRegisters) (by decide +kernel) branch
    simp only [mixColumnsEvents, selectMixColumns, if_pos executeS, if_pos executeT]
    exact ⟨congrArg₂ List.append test.1 cols.1, cols.2⟩
  · have executeT : ¬(mixColumnsEnabled t = true) := fun h => executeS (decision.trans h)
    simp only [mixColumnsEvents, selectMixColumns, if_neg executeS, if_neg executeT, List.append_nil]
    exact ⟨test.1, branch⟩

end Crypto.AES128CTR.RISCV64
