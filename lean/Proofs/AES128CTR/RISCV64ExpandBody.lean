import Proofs.AES128CTR.RISCV64ExpandInitial
import Proofs.AES128CTR.RISCV64ScheduleLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key)
open Crypto.ARM64.Imported (region_store_delta write64_cells_outside)

def executeExpandRaw (s : CPU) : CPU := runRawExpansion (expandPrepare s) 40
def expandScheduleStart (s : CPU) : CPU := scheduleReset.step (executeExpandRaw s)
def executeExpandBody (s : CPU) : CPU := runScheduleRounds (expandScheduleStart s) 11
def expandOutputSlot (s : CPU) (i : Fin 11) : BitVec 64 := s.reg 11#5 + BitVec.ofNat 64 (64 * i.val)

structure OutsideExpandBody (s : CPU) (p : BitVec 64) : Prop where
  schedule : 704 ≤ (p - s.reg 11#5).toNat
  work : 560 ≤ (p - (expandStack s - 320#64)).toNat

structure ExpandBodyAccess (s : CPU) : Prop where
  key : ExpandKeyInput s
  constants : ExpansionConstants (expandPrepare s)
  raw : RawExpansionAccess (expandPrepare s) 40
  apart : ScheduleDisjoint (expandScheduleStart s)
  slots : ∀ i : Fin 11, BitsliceLeafSeparation (enterScheduleSlot (runScheduleRounds (expandScheduleStart s) i.val))

structure ExpandBodyResult (base : BitVec 64) (s out : CPU) (key : AES128Key) : Prop where
  values : ∀ i : Fin 11, readPlanesAt out (expandOutputSlot s i) = schedulePlanes key i
  stack : out.reg 2#5 = expandStack s
  pc : out.pc = expandPC base 0x102
  outside : ∀ p, OutsideExpandBody s p → out.mem.cells p = (expandSavedMemory s).cells p

private theorem schedule_source_ref (s : CPU) (key : AES128Key)
    (words : ∀ i : Fin 44, rawWord s i.val = (expandWords key).getD i.val 0) (r : Fin 11) :
    scheduleSourceWords s r = roundWords (expandWords key) r := by
  funext lane
  let first := 4 * r.val + 2 * (lane.val % 2)
  have fit : first + 1 < 44 := by dsimp only [first]; have := r.isLt; omega
  have low : scheduleSourceAddress s r lane = rawWordAddress s first := by
    unfold scheduleSourceAddress rawWordAddress first
    rw [show 16 * r.val + 8 * (lane.val % 2) = 4 * (4 * r.val + 2 * (lane.val % 2)) by omega]
  have high : rawWordAddress s first + 4#64 = rawWordAddress s (first + 1) := by
    unfold rawWordAddress
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  unfold scheduleSourceWords roundWords
  rw [low, Crypto.AES128CTR.ARM64.read64_pair, high]
  exact congrArg₂ (· ++ ·) (words ⟨first + 1, fit⟩) (words ⟨first, by omega⟩)

private theorem schedule_reset_effect (s : CPU) :
    scheduleReset.step s = (s.advance 2).put 19#5 0#64 := by
  change (s.advance 2).put 19#5 (s.reg 0#5 + 0#64) = _
  rw [show s.reg 0#5 = 0#64 from rfl]
  rfl

private theorem expand_floor_offset (s : CPU) (n : Nat) :
    expandStack s + BitVec.ofNat 64 n = (expandStack s - 320#64) + BitVec.ofNat 64 (320 + n) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 320 = 320#64 from rfl, BitVec.sub_add_cancel]

private theorem expand_body_cells (s opened ready out : CPU) (base p : BitVec 64)
    (apart : OutsideExpandBody s p)
    (readySP : ready.reg 2#5 = expandStack s) (schedule : ready.reg 18#5 = s.reg 11#5)
    (openedMem : opened.mem = expandCopiedMemory s)
    (raw : ready.mem.cells p = opened.mem.cells p) (finished : ScheduleProgress base ready out 11) :
    out.mem.cells p = (expandSavedMemory s).cells p := by
  have slot : 704 ≤ (p - ready.reg 18#5).toNat := by rw [schedule]; exact apart.schedule
  have site : ready.reg 2#5 - 16#64 = (expandStack s - 320#64) + BitVec.ofNat 64 304 := by
    rw [readySP]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have below : 16 ≤ (p - (ready.reg 2#5 - 16#64)).toNat := by
    rw [site]
    exact region_store_delta _ _ _ _ _ (by decide) apart.work
  have lo : 8 ≤ (p - expandStack s).toNat := by
    rw [← BitVec.add_zero (expandStack s), expand_floor_offset s 0]
    exact region_store_delta _ _ _ _ _ (by decide) apart.work
  have hi : 8 ≤ (p - (expandStack s + 8#64)).toNat := by
    rw [expand_floor_offset s 8]
    exact region_store_delta _ _ _ _ _ (by decide) apart.work
  have checked := (finished.outside p ⟨slot, below⟩).trans raw
  rw [openedMem, expandCopiedMemory, write64_cells_outside _ _ _ _ hi, write64_cells_outside _ _ _ _ lo] at checked
  exact checked

attribute [local irreducible] expandPrepare runRawExpansion runScheduleRounds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
private theorem expand_after_raw (base : BitVec 64) (s opened words : CPU) (key : AES128Key)
    (aligned : base.toNat % 2 = 0) (output : opened.reg 18#5 = s.reg 11#5) (openedSP : opened.reg 2#5 = expandStack s)
    (openedMem : opened.mem = expandCopiedMemory s) (raw : RawExpansionProgress base opened words key 40)
    (apart : ScheduleDisjoint (scheduleReset.step words))
    (slots : ∀ i : Fin 11, BitsliceLeafSeparation (enterScheduleSlot (runScheduleRounds (scheduleReset.step words) i.val))) :
    ExpandBodyResult base s (runScheduleRounds (scheduleReset.step words) 11) key := by
  let ready := scheduleReset.step words
  have readyEq : ready = (words.advance 2).put 19#5 0#64 := schedule_reset_effect words
  have readySP : ready.reg 2#5 = expandStack s := by
    rw [readyEq]
    simpa (config := {decide := true}) [Crypto.RISCV64.reg_put] using raw.stack.trans openedSP
  have schedule : ready.reg 18#5 = s.reg 11#5 := by
    rw [readyEq]
    simpa (config := {decide := true}) [Crypto.RISCV64.reg_put] using raw.schedule.trans output
  have readyCount : ready.reg 19#5 = 0#64 := by
    rw [readyEq]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have readyPC : ready.pc = expandPC base 0xba := by
    rw [readyEq, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, show words.pc = expandPC base 0xb8 from raw.pc]
    exact expand_pc_plus base 0xb8 2
  have memory : ready.mem = words.mem := by rw [readyEq]; rfl
  have ref (i : Fin 44) : rawWord ready i.val = (expandWords key).getD i.val 0 := by
    have same : rawWord ready i.val = rawWord words i.val := by
      unfold rawWord rawWordAddress
      rw [memory, readySP, raw.stack, openedSP]
    exact same.trans (raw.words i i.isLt)
  have finished := schedule_loop_effect base ready 11 (by decide) readyPC aligned readyCount slots apart
  change ExpandBodyResult base s (runScheduleRounds ready 11) key
  generalize runScheduleRounds ready 11 = out at finished ⊢
  refine ⟨?_, finished.stack.trans readySP, finished.pc, ?_⟩
  · intro i
    have address : expandedSlotAddress ready i = expandOutputSlot s i := by unfold expandedSlotAddress expandOutputSlot; rw [schedule]
    rw [← address, finished.values, if_pos i.isLt, schedule_source_ref ready key ref]
    rfl
  · intro p away
    have box : OutsideSubWord opened p := by
      refine ⟨?_, ?_⟩
      · rw [subWordBuffer, openedSP, expand_floor_offset s 176]
        exact region_store_delta _ _ _ _ _ (by decide) away.work
      · rw [openedSP]
        exact Nat.le_trans (by decide) away.work
    have source : 176 ≤ (p - opened.reg 2#5).toNat := by
      rw [openedSP, ← BitVec.add_zero (expandStack s), expand_floor_offset s 0]
      exact region_store_delta _ _ _ _ _ (by decide) away.work
    have original : ready.mem.cells p = opened.mem.cells p := by rw [memory]; exact raw.exterior p ⟨box, source⟩
    exact expand_body_cells s opened ready out base p away readySP schedule openedMem original finished

set_option maxRecDepth 8192 in
theorem expand_body_effect (base : BitVec 64) (s : CPU) (key : AES128Key) (pc : s.pc = expandPC base 0)
    (aligned : base.toNat % 2 = 0) (access : ExpandBodyAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    ExpandBodyResult base s (executeExpandBody s) key := by
  let opened := expandPrepare s
  obtain ⟨_, output, index, _, openedSP, _, cursor⟩ := expand_prepare_effect base s pc
  have raw := raw_expansion_effect base opened key 40 (by decide) cursor aligned index
    (expand_prepared_words base s key pc access.key encoded) access.constants access.raw
  exact expand_after_raw base s opened (executeExpandRaw s) key aligned output openedSP
    (expand_prepared_memory base s pc access.key) raw access.apart access.slots

end Crypto.AES128CTR.RISCV64
