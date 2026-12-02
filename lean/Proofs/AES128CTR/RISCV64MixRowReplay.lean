import Proofs.AES128CTR.RISCV64MixLoop
import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)

private def address (base : BitVec 64) (off : Nat) : BitVec 64 :=
  CtrRoutine.mix.address base + BitVec.ofNat 64 off

private theorem address_plus (base : BitVec 64) (off width : Nat) :
    address base off + BitVec.ofNat 64 width = address base (off + width) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem mix_row_fragments_checked :
    checkFragment .mix 0xf6 (shiftRowsCode ++ [mixColumnGate 0x3a#64]) = true ∧
    checkFragment .mix 0x14c (rotateOneCode ++ rotateTwoCode) = true ∧
    checkFragment .mix 0x17c (mixRowStore true) = true ∧
    checkFragment .mix 0x184 (mixRowStore false ++ mixRowLatch) = true := by
  decide +kernel

private theorem shift_rows_data (s : CPU) (read : (Access.read (mixPlaneAddress s) .double).permitted s.mem = true) :
    DataGrants (shiftRowsCode ++ [mixColumnGate 0x3a#64]) s := by
  let op : Op := .core (Crypto.Poly1305.RISCV64.scalar (.add 28 10 5) 4)
  let load : Op := .core (Crypto.Poly1305.RISCV64.scalar (.load .double 6 28 0) 4)
  let tail := (shiftRowsCode ++ [mixColumnGate 0x3a#64]).drop 2
  change DataGrants (op :: load :: tail) s
  refine ⟨rfl, ?_, DataGrants.no_memory tail _ (by decide +kernel)⟩
  have pointer : (op.step s).reg 28#5 = mixPlaneAddress s := by
    change ((s.advance 4).put 28#5 (s.reg 10#5 + s.reg 5#5)).reg 28#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, mixPlaneAddress]
  change ([Access.read ((op.step s).reg 28#5 + 0#64) .double]).all (Access.permitted (op.step s).mem) = true
  rw [pointer, BitVec.add_zero]
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using op.permitted_after s _ read

private theorem mix_row_store_data (s : CPU) (scratch : Bool)
    (write : (Access.write (mixStoreAddress s scratch) .double).permitted s.mem = true) :
    DataGrants (mixRowStore scratch) s := by
  cases scratch <;>
    refine ⟨rfl, ?_, True.intro⟩ <;>
    change ([Access.write ((((s.advance 4).put _ _).reg _) + 0#64) .double]).all (Access.permitted s.mem) = true <;>
    simpa (config := {decide := true}) [Crypto.RISCV64.reg_put, mixStoreAddress] using write

private theorem run_gate (s : CPU) :
    runDecoded [mixColumnGate 0x3a#64] s = (mixColumnGate 0x3a#64).step s := rfl

private def rowStageEvents (s : CPU) : List (List Access) :=
  observations (shiftRowsCode ++ [mixColumnGate 0x3a#64]) s ++
    if s.reg 12#5 = 0#64 then [] else
      observations (rotateOneCode ++ rotateTwoCode) (mixRowSelect s) ++
        observations (mixRowStore true) (rotateColumns (mixRowSelect s))

private def rowCycleEvents (s : CPU) : List (List Access) :=
  rowStageEvents s ++ observations (mixRowStore false ++ mixRowLatch) (mixRowStage s)

def mixRowsEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => mixRowsEvents s n ++ rowCycleEvents (runMixRows s n)

attribute [local irreducible] runDecoded mixRowSelect mixRowStage

set_option maxRecDepth 8192 in
private theorem mix_row_stage_native (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0xf6) (masks : MixMasks s)
    (read : (Access.read (mixPlaneAddress s) .double).permitted s.mem = true)
    (scratch : s.reg 12#5 ≠ 0#64 → (Access.write (mixStoreAddress s true) .double).permitted s.mem = true)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (rowStageEvents s) (mixRowStage s) ∧
      (mixRowStage s).pc = address base 0x184 ∧
      (mixRowStage s).reg 10#5 = s.reg 10#5 ∧ (mixRowStage s).reg 5#5 = s.reg 5#5 ∧ (rowStageEvents s).length ≤ 36 := by
  let selected := mixRowSelect s
  have ran := fragment_observed mix_row_fragments_checked.1 pc code entry (shift_rows_data s read)
  rw [run_append] at ran
  rw [run_gate] at ran
  have guard : CtrNativeRun base s (observations (shiftRowsCode ++ [mixColumnGate 0x3a#64]) s) selected := by simpa only [selected, mixRowSelect, mixRowShift] using ran
  have headSize : (shiftRowsCode ++ [mixColumnGate 0x3a#64]).length = 22 := by decide +kernel
  obtain ⟨_, kept, cursor⟩ := row_select_effect s masks
  have selectedPC := show selected.pc = _ from cursor
  rw [pc] at selectedPC
  have data := kept.regs 10#5 (by unfold keptShiftRegister; decide)
  have index := kept.regs 5#5 (by unfold keptShiftRegister; decide)
  have stack := kept.regs 2#5 (by unfold keptShiftRegister; decide)
  unfold mixRowStage
  by_cases last : s.reg 12#5 = 0#64
  · rw [if_pos last, rowStageEvents, if_pos last, List.append_nil]
    refine ⟨guard, ?_, data, index, by rw [observations_length, headSize]; decide⟩
    rw [selectedPC, if_pos last, address_plus base 0xf6 0x8e]
  · rw [if_neg last]
    let rotated := rotateColumns selected
    have atRotate : selected.pc = address base 0x14c := by
      rw [selectedPC, if_neg last, address_plus base 0xf6 0x56]
    have ops : DataGrants (rotateOneCode ++ rotateTwoCode) selected := DataGrants.no_memory _ _ (by decide +kernel)
    have rotation := fragment_observed mix_row_fragments_checked.2.1 atRotate
      (guard.keeps_code code) (guard.keeps_exec entry) ops
    have front := guard.append rotation
    have atStore : rotated.pc = address base 0x17c := by
      have pos := linear_run_pc (rotateOneCode ++ rotateTwoCode) selected (by decide +kernel)
      rw [show rotated.pc = _ from pos, atRotate,
        show ((rotateOneCode ++ rotateTwoCode).map Op.width).sum = 48 by decide +kernel, address_plus base 0x14c 48]
    have keep (r : Reg) (member : r ∈ ([2#5, 5#5, 10#5] : List Reg)) :
        rotated.reg r = selected.reg r :=
      (FixedOperands.of_check (by decide +kernel : checkFixedOperands [2#5, 5#5, 10#5] (rotateOneCode ++ rotateTwoCode) = true)).keeps _ _ member
    have store : (Access.write (mixStoreAddress rotated true) .double).permitted rotated.mem = true := by
      have target : mixStoreAddress rotated true = mixStoreAddress s true := by
        change rotated.reg 2#5 + rotated.reg 5#5 = s.reg 2#5 + s.reg 5#5
        rw [keep 2#5 (by decide), keep 5#5 (by decide), stack, index]
      rw [target]
      exact front.permitted_after _ (scratch last)
    have wrote := fragment_observed mix_row_fragments_checked.2.2.1 atStore
      (front.keeps_code code) (front.keeps_exec entry) (mix_row_store_data rotated true store)
    obtain ⟨_, regs, afterStore⟩ := mix_row_store_effect rotated true
    have finalPC : (runDecoded (mixRowStore true) rotated).pc = address base 0x184 := by
      rw [afterStore, atStore, address_plus base 0x17c 8]
    rw [rowStageEvents, if_neg last, ← List.append_assoc]
    refine ⟨front.append wrote, finalPC, ?_, ?_, ?_⟩
    · exact (regs 10#5 (by decide)).trans ((keep 10#5 (by decide)).trans data)
    · exact (regs 5#5 (by decide)).trans ((keep 5#5 (by decide)).trans index)
    · simp only [List.length_append, observations_length, headSize,
        show (rotateOneCode ++ rotateTwoCode).length = 12 by decide +kernel, show (mixRowStore true).length = 2 by rfl]
      decide

set_option maxRecDepth 8192 in
private theorem mix_row_cycle_native (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0xf6) (masks : MixMasks s)
    (read : (Access.read (mixPlaneAddress s) .double).permitted s.mem = true)
    (write : (Access.write (mixPlaneAddress s) .double).permitted s.mem = true)
    (scratch : s.reg 12#5 ≠ 0#64 → (Access.write (mixStoreAddress s true) .double).permitted s.mem = true)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (rowCycleEvents s) (runMixRowCycle s) ∧ (rowCycleEvents s).length ≤ 41 := by
  let ready := mixRowStage s
  obtain ⟨front, cursor, data, index, headSize⟩ := mix_row_stage_native base s pc masks read scratch code entry
  have target : mixStoreAddress ready false = mixPlaneAddress s := by
    change ready.reg 10#5 + ready.reg 5#5 = s.reg 10#5 + s.reg 5#5
    rw [data, index]
  have grants : DataGrants (mixRowStore false ++ mixRowLatch) ready := by
    refine (data_grants_append _ _ _).mpr ⟨mix_row_store_data ready false ?_, DataGrants.no_memory _ _ (by decide +kernel)⟩
    rw [target]
    exact front.permitted_after _ write
  have back := fragment_observed mix_row_fragments_checked.2.2.2 cursor
    (front.keeps_code code) (front.keeps_exec entry) grants
  rw [run_append] at back
  refine ⟨front.append back, ?_⟩
  simp only [rowCycleEvents, List.length_append, observations_length, show (mixRowStore false ++ mixRowLatch).length = 5 by rfl]
  omega

structure MixRowPermissions (s : CPU) : Prop where
  reads : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 10#5) i) .double).permitted s.mem = true
  writes : ∀ i : Fin 8, (Access.write (mixLaneAddress (s.reg 10#5) i) .double).permitted s.mem = true
  scratch : s.reg 12#5 ≠ 0#64 → ∀ i : Fin 8,
    (Access.write (mixLaneAddress (s.reg 2#5) i) .double).permitted s.mem = true

attribute [local irreducible] runMixRowCycle

set_option maxRecDepth 8192 in
theorem mix_rows_observed (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0xf6)
    (initial : s.reg 5#5 = 0#64) (masks : MixMasks s)
    (apart : mixColumnsEnabled s = true → MixPlaneSeparation (s.reg 10#5) (s.reg 2#5))
    (grants : MixRowPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 8) :
    CtrNativeRun base s (mixRowsEvents s n) (runMixRows s n) ∧ (mixRowsEvents s n).length ≤ 41 * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let before := runMixRows s n
    let i : Fin 8 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    have phase := mix_rows_effect s n (by omega) initial masks apart
    have cursor : before.pc = address base 0xf6 := by
      rw [phase.pc, pc, if_pos (by omega : n < 8), BitVec.add_zero]
    have data := phase.regs 10#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)
    have stack := phase.regs 2#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)
    have mode := phase.regs 12#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)
    have plane : mixPlaneAddress before = mixLaneAddress (s.reg 10#5) i := by
      rw [mixPlaneAddress, data, phase.index]
      rfl
    have scratch : mixStoreAddress before true = mixLaneAddress (s.reg 2#5) i := by
      change before.reg 2#5 + before.reg 5#5 = _
      rw [stack, phase.index]
      rfl
    obtain ⟨back, tailSize⟩ := mix_row_cycle_native base before cursor phase.masks
      (by rw [plane]; exact front.permitted_after _ (grants.reads i))
      (by rw [plane]; exact front.permitted_after _ (grants.writes i))
      (by rw [mode, scratch]; exact fun active => front.permitted_after _ (grants.scratch active i))
      (front.keeps_code code) (front.keeps_exec entry)
    refine ⟨front.append back, ?_⟩
    rw [mixRowsEvents, List.length_append, Nat.mul_succ]
    change (mixRowsEvents s n).length + (rowCycleEvents before).length ≤ _
    omega

theorem mix_rows_native (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0xf6)
    (initial : s.reg 5#5 = 0#64) (masks : MixMasks s)
    (apart : mixColumnsEnabled s = true → MixPlaneSeparation (s.reg 10#5) (s.reg 2#5))
    (grants : MixRowPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 8) :
    ∃ events, CtrNativeRun base s events (runMixRows s n) ∧ events.length ≤ 41 * n :=
  ⟨_, mix_rows_observed base s pc initial masks apart grants code entry n bound⟩

def mixPublicRegisters : List Reg := [0#5, 1#5, 2#5, 10#5, 11#5, 12#5]
def rowPublicRegisters : List Reg := 5#5 :: mixPublicRegisters

set_option maxRecDepth 8192 in
private theorem row_stage_public {s t : CPU} (same : PublicFlow rowPublicRegisters s t) :
    rowStageEvents s = rowStageEvents t ∧ PublicFlow rowPublicRegisters (mixRowStage s) (mixRowStage t) := by
  have prefixFlow := public_fragment (ops := shiftRowsCode ++ [mixColumnGate 0x3a#64]) (selected := rowPublicRegisters)
    (by decide +kernel) same
  have guard := prefixFlow.2
  rw [run_append, run_append, run_gate, run_gate] at guard
  have selected : PublicFlow rowPublicRegisters (mixRowSelect s) (mixRowSelect t) := by
    simpa only [mixRowSelect, mixRowShift] using guard
  have mode := same.regs 12#5 (by simp [rowPublicRegisters, mixPublicRegisters])
  by_cases lastS : s.reg 12#5 = 0#64
  · have lastT := mode.symm.trans lastS
    simp only [rowStageEvents, mixRowStage, if_pos lastS, if_pos lastT, List.append_nil]
    exact ⟨prefixFlow.1, selected⟩
  · have lastT : t.reg 12#5 ≠ 0#64 := fun z => lastS (mode.trans z)
    have spin := public_fragment (ops := rotateOneCode ++ rotateTwoCode) (selected := rowPublicRegisters)
      (by decide +kernel) selected
    have ready : PublicFlow rowPublicRegisters (rotateColumns (mixRowSelect s)) (rotateColumns (mixRowSelect t)) := spin.2
    have stored := public_fragment (ops := mixRowStore true) (selected := rowPublicRegisters) (by decide +kernel) ready
    simp only [rowStageEvents, mixRowStage, if_neg lastS, if_neg lastT]
    exact ⟨congrArg₂ List.append prefixFlow.1 (congrArg₂ List.append spin.1 stored.1), stored.2⟩

theorem mix_rows_public_trace {s t : CPU} (n : Nat) (same : PublicFlow rowPublicRegisters s t) :
    mixRowsEvents s n = mixRowsEvents t n ∧ PublicFlow rowPublicRegisters (runMixRows s n) (runMixRows t n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    have phase := row_stage_public ih.2
    have latch := public_fragment (ops := mixRowStore false ++ mixRowLatch) (selected := rowPublicRegisters)
      (by decide +kernel) phase.2
    refine ⟨congrArg₂ List.append ih.1 (congrArg₂ List.append phase.1 latch.1), ?_⟩
    simpa only [run_append, runMixRows, runMixRowCycle, runMixRow] using latch.2

end Crypto.AES128CTR.RISCV64
