import Proofs.AES128CTR.RISCV64MixLeaf
import Proofs.AES128CTR.RISCV64MixRowReplay
import Proofs.AES128CTR.RISCV64MixColumnReplay
import Proofs.AES128CTR.RISCV64MixKeyReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (region_store_delta)

private def address (base : BitVec 64) (off : Nat) : BitVec 64 :=
  CtrRoutine.mix.address base + BitVec.ofNat 64 off

private theorem address_plus (base : BitVec 64) (off width : Nat) :
    address base off + BitVec.ofNat 64 width = address base (off + width) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

private def frameWord (sp : BitVec 64) (i : Fin 6) : BitVec 64 :=
  sp + BitVec.ofNat 64 (64 + 8 * i.val)

structure MixPermissions (s : CPU) : Prop where
  savedRead : ∀ i : Fin 6, (Access.read (frameWord (mixStack s) i) .double).permitted s.mem = true
  savedWrite : ∀ i : Fin 6, (Access.write (frameWord (mixStack s) i) .double).permitted s.mem = true
  dataRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 10#5) i) .double).permitted s.mem = true
  dataWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (s.reg 10#5) i) .double).permitted s.mem = true
  keyRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 11#5) i) .double).permitted s.mem = true
  scratchRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (mixStack s) i) .double).permitted s.mem = true
  scratchWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (mixStack s) i) .double).permitted s.mem = true

set_option maxRecDepth 8192 in
theorem mix_leaf_fragments_checked :
    checkFragment .mix 2 mixSaveCode = true ∧
      checkFragment .mix 16 (mixMasksCode ++ [mixClearIndex]) = true ∧
      checkFragment .mix 0x22c mixRestoreCode = true := by
  decide +kernel

private theorem saved_words_data (s : CPU) (ops : List Op) (write : Bool)
    (fixed : FixedOperands [2#5] ops)
    (addresses : ops.filterMap Op.memoryOperand =
      (List.finRange 6).map (fun i => ⟨write, 2#5, BitVec.ofNat 64 (64 + 8 * i.val), .double⟩))
    (rights : ∀ i : Fin 6, (DataOperand.access ⟨write, 2#5, BitVec.ofNat 64 (64 + 8 * i.val), .double⟩ s).permitted s.mem = true) :
    DataGrants ops s := by
  apply DataGrants.of_fixed_operands _ _ _ fixed
  intro op hit operand shape
  have member := List.mem_filterMap.mpr ⟨op, hit, shape⟩
  rw [addresses] at member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact rights i

private theorem save_data (s : CPU) (perms : MixPermissions s) : DataGrants mixSaveCode s := by
  let reserve : Op := .core (Crypto.Poly1305.RISCV64.scalar (.addi 2 2 (-112#64)) 2)
  let saved := mixSaveCode.drop 1
  change DataGrants (reserve :: saved) s
  refine ⟨rfl, saved_words_data (reserve.step s) saved true (FixedOperands.of_check (by decide +kernel)) (by decide +kernel) ?_⟩
  have stack : (reserve.step s).reg 2#5 = mixStack s := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-112#64))).reg 2#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, mixStack, BitVec.sub_eq_add_neg]
  intro i
  change (Access.write ((reserve.step s).reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted s.mem = true
  rw [stack]
  exact perms.savedWrite i

private theorem restore_data (s : CPU)
    (perms : ∀ i : Fin 6, (Access.read (frameWord (s.reg 2#5) i) .double).permitted s.mem = true) :
    DataGrants mixRestoreCode s := by
  have split := (List.take_append_drop 6 mixRestoreCode).symm
  rw [split, data_grants_append]
  exact ⟨saved_words_data s _ false (FixedOperands.of_check (by decide +kernel)) (by decide +kernel) perms,
    DataGrants.no_memory _ _ (by decide +kernel)⟩

private theorem run_reset (s : CPU) : runDecoded [mixKeyReset] s = mixKeyReset.step s := rfl

private def mixEnterEvents (s : CPU) : List (List Access) :=
  observations mixSaveCode s ++ observations (mixMasksCode ++ [mixClearIndex]) (runDecoded mixSaveCode s)

private def mixBeforeKeyEvents (s : CPU) : List (List Access) :=
  let rows := runMixRows s 8
  (mixRowsEvents s 8 ++ mixColumnsEvents rows) ++ observations [mixKeyReset] (selectMixColumns rows)

private def mixBodyEvents (s : CPU) : List (List Access) :=
  mixBeforeKeyEvents s ++ keyLoopEvents (mixBeforeKey s) false 8

def mixEvents (s : CPU) : List (List Access) :=
  (mixEnterEvents s ++ mixBodyEvents (mixEnter s)) ++ observations mixRestoreCode (mixBody s)

attribute [local irreducible] runDecoded runMixRows selectMixColumns runMixKey

set_option maxRecDepth 8192 in
private theorem mix_enter_native (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.mix.address base + 2#64)
    (perms : MixPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (mixEnterEvents s) (mixEnter s) ∧ (mixEnterEvents s).length = 85 ∧
      (mixEnter s).pc = address base 0xf8 ∧ MixMasks (mixEnter s) ∧ (mixEnter s).reg 5#5 = 0#64 ∧
      (mixEnter s).reg 2#5 = mixStack s ∧
      (mixEnter s).reg 10#5 = s.reg 10#5 ∧ (mixEnter s).reg 11#5 = s.reg 11#5 ∧ (mixEnter s).reg 12#5 = s.reg 12#5 := by
  let saved := runDecoded mixSaveCode s
  have start : s.pc = address base 2 := pc
  have front := fragment_observed mix_leaf_fragments_checked.1 start code entry (save_data s perms)
  obtain ⟨_, cursor, stack, regs⟩ := mix_save_effect s
  have next : saved.pc = address base 16 := by rw [show saved.pc = _ from cursor, start, address_plus base 2 14]
  have setup := fragment_observed mix_leaf_fragments_checked.2.1 next
    (front.keeps_code code) (front.keeps_exec entry) (DataGrants.no_memory _ _ (by decide +kernel))
  obtain ⟨masks, _, pos, index, data, key, mode, _, sp⟩ := mix_mask_setup_effect saved
  have finalPC : (mixEnter s).pc = address base 0xf8 := by
    change (runMixMaskSetup saved).pc = _
    rw [pos, next, address_plus base 16 232]
  have length : (mixEnterEvents s).length = 85 := by simp only [mixEnterEvents, List.length_append, observations_length]; decide +kernel
  exact ⟨front.append setup, length, finalPC, masks, index, sp.trans stack,
    data.trans (regs _ (by decide)), key.trans (regs _ (by decide)), mode.trans (regs _ (by decide))⟩

structure MixBodyPermissions (s : CPU) : Prop where
  rows : MixRowPermissions s
  scratchRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 2#5) i) .double).permitted s.mem = true
  keyRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 11#5) i) .double).permitted s.mem = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem before_key_native (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0xf8)
    (index : s.reg 5#5 = 0#64) (masks : MixMasks s)
    (apart : mixColumnsEnabled s = true → MixPlaneSeparation (s.reg 10#5) (s.reg 2#5))
    (perms : MixBodyPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (mixBeforeKeyEvents s) (mixBeforeKey s) ∧ (mixBeforeKeyEvents s).length ≤ 365 := by
  let rows := runMixRows s 8
  let columns := selectMixColumns rows
  obtain ⟨front, rowCount⟩ := mix_rows_observed base s pc index masks apart perms.rows code entry 8 (by decide)
  have effect := mix_rows_effect s 8 (by decide) index masks apart
  have atColumns : rows.pc = address base 0x198 := by
    rw [effect.pc, pc, if_neg (by decide : ¬ 8 < 8), address_plus base 0xf8 0xa0]
  have data : rows.reg 10#5 = s.reg 10#5 := effect.regs _ (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)
  have stack : rows.reg 2#5 = s.reg 2#5 := effect.regs _ (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)
  have permissions : MixColumnPermissions rows := by
    constructor <;> intro i
    · rw [data]; exact front.permitted_after _ (perms.rows.reads i)
    · rw [data]; exact front.permitted_after _ (perms.rows.writes i)
    · rw [stack]; exact front.permitted_after _ (perms.scratchRead i)
  obtain ⟨ranColumns, columnCount⟩ := mix_columns_observed base rows atColumns
    (fun _ => permissions) (front.keeps_code code) (front.keeps_exec entry)
  have before := front.append ranColumns
  have cursor := (mix_column_selection_effect rows).2.2.1
  have atReset : columns.pc = address base 0x208 := by
    rw [show columns.pc = _ from cursor, atColumns, address_plus base 0x198 112]
  have reset := fragment_observed mix_column_fragments_checked.2.2 atReset
    (before.keeps_code code) (before.keeps_exec entry) (DataGrants.no_memory _ _ (by decide +kernel))
  rw [run_reset] at reset
  have rowsLimit : (mixRowsEvents s 8).length ≤ 328 := rowCount
  refine ⟨before.append reset, ?_⟩
  simp only [mixBeforeKeyEvents, List.length_append, observations_length, List.length_singleton]
  change (mixRowsEvents s 8).length + (mixColumnsEvents rows).length + 1 ≤ _
  omega

set_option maxRecDepth 8192 in
private theorem mix_body_native (base : BitVec 64) (s : CPU) (pc : s.pc = address base 0xf8)
    (index : s.reg 5#5 = 0#64) (masks : MixMasks s)
    (apart : mixColumnsEnabled s = true → MixPlaneSeparation (s.reg 10#5) (s.reg 2#5))
    (keyApart : MixKeySeparation s)
    (perms : MixBodyPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (mixBodyEvents s) (runMixKey (mixBeforeKey s) 8) ∧ (mixBodyEvents s).length ≤ 437 ∧
      (runMixKey (mixBeforeKey s) 8).pc = address base 0x22c ∧ (runMixKey (mixBeforeKey s) 8).reg 2#5 = s.reg 2#5 := by
  let ready := mixBeforeKey s
  obtain ⟨front, headSize⟩ := before_key_native base s pc index masks apart perms code entry
  have effect := mix_before_key_effect s index masks apart
  have atKey : ready.pc = keyLoopPC base false := by
    rw [effect.pc, pc, address_plus base 0xf8 0x112]
    rfl
  have data : ready.reg 10#5 = s.reg 10#5 := effect.regs _ (by unfold MixArgument; decide)
  have key : ready.reg 11#5 = s.reg 11#5 := effect.regs _ (by unfold MixArgument; decide)
  have apart' : MixKeySeparation ready := by
    change ∀ i j : Fin 8, 64 ≤ (mixLaneAddress (ready.reg 11#5) i + BitVec.ofNat 64 j.val - ready.reg 10#5).toNat
    rw [key, data]
    exact keyApart
  have rights : KeyLoopPermissions ready false := by
    constructor <;> intro i
    · change (Access.read (mixLaneAddress (ready.reg 10#5) i) .double).permitted ready.mem = true
      rw [data]; exact front.permitted_after _ (perms.rows.reads i)
    · change (Access.read (mixLaneAddress (ready.reg 11#5) i) .double).permitted ready.mem = true
      rw [key]; exact front.permitted_after _ (perms.keyRead i)
    · change (Access.write (mixLaneAddress (ready.reg 10#5) i) .double).permitted ready.mem = true
      rw [data]; exact front.permitted_after _ (perms.rows.writes i)
  obtain ⟨back, tailSize⟩ := key_loop_observed base ready false atKey effect.count apart' rights
    (front.keeps_code code) (front.keeps_exec entry) 8 (by decide)
  have fin := mix_key_effect ready 8 (by decide) effect.count apart'
  have cursor : (runMixKey ready 8).pc = address base 0x22c := by
    have readyPC : ready.pc = address base 0x20a := atKey
    rw [fin.pc, readyPC, if_neg (by decide : ¬ 8 < 8), address_plus base 0x20a 34]
  have stack : (runMixKey ready 8).reg 2#5 = s.reg 2#5 :=
    (fin.regs _ (by unfold mixKeyRegisters; decide)).trans (effect.regs _ (by unfold MixArgument; decide))
  have length : (mixBodyEvents s).length ≤ 437 := by
    simp only [mixBodyEvents, List.length_append]
    change (mixBeforeKeyEvents s).length + (keyLoopEvents ready false 8).length ≤ _
    omega
  have ran : CtrNativeRun base s (mixBodyEvents s) (runMixKey ready 8) := by
    unfold runMixKey
    exact front.append back
  exact ⟨ran, length, cursor, stack⟩

attribute [local irreducible] mixEnter mixBeforeKey

set_option maxRecDepth 8192 in
theorem mix_leaf_observed (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.mix.address base + 2#64)
    (access : MixLeafAccess s) (perms : MixPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (mixEvents s) (executeMix s) ∧ (mixEvents s).length ≤ 531 := by
  have initialized := mix_enter_native base s pc perms code entry
  unfold executeMix mixEvents mixBody
  generalize mixEnter s = ready at initialized ⊢
  obtain ⟨front, headSize, readyPC, masks, index, stack, data, key, mode⟩ := initialized
  have apart (active : mixColumnsEnabled ready = true) : MixPlaneSeparation (ready.reg 10#5) (ready.reg 2#5) := by
    have sameMode : mixColumnsEnabled ready = mixColumnsEnabled s := by rw [mixColumnsEnabled, mode]; rfl
    rw [data, stack]
    refine ⟨?_, access.scratchOutsideData (sameMode.symm.trans active)⟩
    intro i j k
    exact region_store_delta _ _ _ _ _ (by have := j.isLt; omega) (access.dataOutsideStack i k)
  have roundKey : MixKeySeparation ready := by
    change ∀ i j : Fin 8, 64 ≤ (mixLaneAddress (ready.reg 11#5) i + BitVec.ofNat 64 j.val - ready.reg 10#5).toNat
    rw [key, data]
    exact access.keyOutsideData
  have rights : MixBodyPermissions ready := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i; rw [data]; exact front.permitted_after _ (perms.dataRead i)
    · intro i; rw [data]; exact front.permitted_after _ (perms.dataWrite i)
    · intro _ i; rw [stack]; exact front.permitted_after _ (perms.scratchWrite i)
    · intro i; rw [stack]; exact front.permitted_after _ (perms.scratchRead i)
    · intro i; rw [key]; exact front.permitted_after _ (perms.keyRead i)
  obtain ⟨ran, bodySize, cursor, bodyStack⟩ := mix_body_native base ready readyPC index masks apart roundKey rights
    (front.keeps_code code) (front.keeps_exec entry)
  have through := front.append ran
  have saved (i : Fin 6) : (Access.read (frameWord ((runMixKey (mixBeforeKey ready) 8).reg 2#5) i) .double).permitted
      (runMixKey (mixBeforeKey ready) 8).mem = true := by
    rw [bodyStack, stack]
    exact through.permitted_after _ (perms.savedRead i)
  have returned := fragment_observed mix_leaf_fragments_checked.2.2 cursor
    (through.keeps_code code) (through.keeps_exec entry) (restore_data _ saved)
  refine ⟨through.append returned, ?_⟩
  simp only [List.length_append, observations_length, headSize, show mixRestoreCode.length = 9 by decide +kernel]
  omega

theorem mix_leaf_native (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.mix.address base + 2#64)
    (access : MixLeafAccess s) (perms : MixPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeMix s) ∧ events.length ≤ 531 :=
  ⟨_, mix_leaf_observed base s pc access perms code entry⟩

set_option maxRecDepth 8192 in
theorem mix_leaf_public_trace {s t : CPU} (same : PublicFlow mixPublicRegisters s t) :
    mixEvents s = mixEvents t := by
  have save := public_fragment (ops := mixSaveCode) (selected := mixPublicRegisters) (by decide +kernel) same
  have prep := public_fragment (ops := mixMasksCode ++ [mixClearIndex]) (selected := rowPublicRegisters) (by decide +kernel) save.2
  have entered : PublicFlow rowPublicRegisters (mixEnter s) (mixEnter t) := by
    simpa only [mixEnter, runMixMaskSetup] using prep.2
  have rows := mix_rows_public_trace 8 entered
  have beforeColumns : PublicFlow mixPublicRegisters (runMixRows (mixEnter s) 8) (runMixRows (mixEnter t) 8) :=
    ⟨rows.2.pc, fun r member => rows.2.regs r (List.mem_cons_of_mem _ member)⟩
  have columns := mix_columns_public_trace beforeColumns
  have reset := public_fragment (ops := [mixKeyReset]) (selected := keyLoopPublicRegisters false) (by decide +kernel) columns.2
  have ready := reset.2
  rw [run_reset, run_reset] at ready
  have setup : PublicFlow (keyLoopPublicRegisters false) (mixBeforeKey (mixEnter s)) (mixBeforeKey (mixEnter t)) := by
    simpa only [mixBeforeKey] using ready
  have keys := key_loop_public_trace false 8 setup
  have afterKey : PublicFlow (keyLoopPublicRegisters false) (mixBody s) (mixBody t) := by
    simpa only [mixBody, runMixKey] using keys.2
  have restore := public_fragment (ops := mixRestoreCode) (selected := []) (by decide +kernel) afterKey
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append save.1 prep.1)
    (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append rows.1 columns.1) reset.1) keys.1)) restore.1

end Crypto.AES128CTR.RISCV64
