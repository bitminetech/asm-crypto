import Proofs.AES128CTR.RISCV64MixRow
import Proofs.ARM64.ImportedHashInitFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (bv_add_sub_add_left region_store_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)

def mixLaneAddress (base : BitVec 64) (i : Fin 8) : BitVec 64 := base + BitVec.ofNat 64 (8 * i.val)
def mixPlanes (s : CPU) (r : Reg) : Planes 64 := fun i => s.mem.read64 (mixLaneAddress (s.reg r) i)
def mixColumnsEnabled (s : CPU) : Bool := s.reg 12#5 != 0#64

structure MixPlaneSeparation (data scratch : BitVec 64) : Prop where
  dataOutside : ∀ (i j k : Fin 8), 8 ≤ (mixLaneAddress data i + BitVec.ofNat 64 k.val - mixLaneAddress scratch j).toNat
  scratchOutside : ∀ (i j k : Fin 8), 8 ≤ (mixLaneAddress scratch i + BitVec.ofNat 64 k.val - mixLaneAddress data j).toNat

def rowDataValue (columns : Bool) (value : BitVec 64) : BitVec 64 :=
  let shifted := shiftRowsPlane value
  if columns then shifted ^^^ rotateOne shifted else shifted

def rowScratchValue (value : BitVec 64) : BitVec 64 :=
  let shifted := shiftRowsPlane value
  let rotated := rotateOne shifted
  rotated ^^^ rotateTwo (shifted ^^^ rotated)

structure OutsideMixWrites (s : CPU) (p : BitVec 64) : Prop where
  data : 64 ≤ (p - s.reg 10#5).toNat
  scratch : mixColumnsEnabled s = true → 64 ≤ (p - s.reg 2#5).toNat

theorem plane_outside_store (m : Crypto.RISCV64.Memory) (read written value : BitVec 64)
    (away : ∀ k : Fin 8, 8 ≤ (read + BitVec.ofNat 64 k.val - written).toNat) :
    (m.write64 written value).read64 read = m.read64 read :=
  read64_eq_of_cells _ (fun k => write64_cells_outside _ _ _ _ (away k))

theorem plane_written (m : Crypto.RISCV64.Memory) (address value : BitVec 64) :
    (m.write64 address value).read64 address = value := by
  have atWord := writeWords_word m address (fun _ => value) 1 0 (by decide) (by decide)
  simpa only [writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atWord

theorem plane_other_lane (m : Crypto.RISCV64.Memory) (base : BitVec 64) (i j : Fin 8) (v : BitVec 64) (apart : i ≠ j) :
    (m.write64 (mixLaneAddress base j) v).read64 (mixLaneAddress base i) = m.read64 (mixLaneAddress base i) := by
  apply plane_outside_store
  intro k
  rw [mixLaneAddress, mixLaneAddress, BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
  have geom : ∀ i j k : Fin 8, i ≠ j →
      8 ≤ (BitVec.ofNat 64 (8 * i.val + k.val) - BitVec.ofNat 64 (8 * j.val)).toNat := by decide +kernel
  exact geom i j k apart

private theorem row_writes (s out : CPU) (i : Fin 8) (index : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val))
    (mem : out.mem = mixRowMemory s) (data : out.reg 10#5 = s.reg 10#5) (scratch : out.reg 2#5 = s.reg 2#5)
    (apart : mixColumnsEnabled s = true → MixPlaneSeparation (s.reg 10#5) (s.reg 2#5)) :
    (∀ j : Fin 8, mixPlanes out 10#5 j =
      if j = i then rowDataValue (mixColumnsEnabled s) (mixPlanes s 10#5 i) else mixPlanes s 10#5 j) ∧
    (mixColumnsEnabled s = true → ∀ j : Fin 8, mixPlanes out 2#5 j =
      if j = i then rowScratchValue (mixPlanes s 10#5 i) else mixPlanes s 2#5 j) ∧
    (∀ p, OutsideMixWrites s p → out.mem.cells p = s.mem.cells p) := by
  have code : out.mem = (if mixColumnsEnabled s then
        s.mem.write64 (mixLaneAddress (s.reg 2#5) i) (rowScratchValue (mixPlanes s 10#5 i)) else s.mem).write64
      (mixLaneAddress (s.reg 10#5) i) (rowDataValue (mixColumnsEnabled s) (mixPlanes s 10#5 i)) := by
    rw [mem]
    simp only [mixRowMemory, mixRowPartial, mixRowDifference, mixRowPlane, mixPlaneAddress, mixLaneAddress,
      mixPlanes, mixStoreAddress, if_true, index]
    by_cases last : s.reg 12#5 = 0#64 <;> simp [last, mixColumnsEnabled, rowDataValue, rowScratchValue]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold mixPlanes
    rw [data, code]
    by_cases same : j = i
    · subst j
      rw [if_pos rfl, plane_written]
      rfl
    · rw [if_neg same, plane_other_lane _ _ _ _ _ same]
      by_cases active : mixColumnsEnabled s = true
      · rw [if_pos active]
        exact plane_outside_store _ _ _ _ ((apart active).dataOutside j i)
      · rw [if_neg active]
  · intro active j
    unfold mixPlanes
    rw [scratch, code, if_pos active, plane_outside_store _ _ _ _ ((apart active).scratchOutside j i)]
    by_cases same : j = i
    · subst j
      rw [if_pos rfl, plane_written]
      rfl
    · rw [if_neg same, plane_other_lane _ _ _ _ _ same]
  · intro p outside
    have fits : 8 * i.val + 8 ≤ 64 := by have := i.isLt; omega
    have far : 8 ≤ (p - mixLaneAddress (s.reg 10#5) i).toNat := region_store_delta _ _ _ _ _ fits outside.data
    rw [code, write64_cells_outside _ _ _ _ far]
    by_cases active : mixColumnsEnabled s = true
    · rw [if_pos active]
      exact write64_cells_outside _ _ _ _ (region_store_delta _ _ _ _ _ fits (outside.scratch active))
    · rw [if_neg active]

def runMixRows (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runMixRowCycle (runMixRows s n)

structure MixRowsProgress (s out : CPU) (n : Nat) : Prop where
  pc : out.pc = s.pc + (if n < 8 then 0#64 else 0xa0#64)
  index : out.reg 5#5 = BitVec.ofNat 64 (8 * n)
  regs : ∀ r, RVRowRegister r → r ≠ 5#5 → out.reg r = s.reg r
  masks : MixMasks out
  data : ∀ i : Fin 8, mixPlanes out 10#5 i =
    if i.val < n then rowDataValue (mixColumnsEnabled s) (mixPlanes s 10#5 i) else mixPlanes s 10#5 i
  scratch : mixColumnsEnabled s = true → ∀ i : Fin 8, mixPlanes out 2#5 i =
    if i.val < n then rowScratchValue (mixPlanes s 10#5 i) else mixPlanes s 2#5 i
  frame : ∀ p, OutsideMixWrites s p → out.mem.cells p = s.mem.cells p

private theorem row_keeps_masks (i : Fin 11) : RVRowRegister (mixMaskRegister i) ∧ mixMaskRegister i ≠ 5#5 := by
  unfold RVRowRegister keptShiftRegister keptRotateRegister
  fin_cases i <;> decide +kernel

attribute [local irreducible] runMixRowCycle

set_option maxRecDepth 8192 in
theorem mix_rows_effect (s : CPU) (n : Nat) (bound : n ≤ 8) (initial : s.reg 5#5 = 0#64) (masks : MixMasks s)
    (apart : mixColumnsEnabled s = true → MixPlaneSeparation (s.reg 10#5) (s.reg 2#5)) :
    MixRowsProgress s (runMixRows s n) n := by
  induction n with
  | zero =>
    refine ⟨(BitVec.add_zero _).symm, initial, fun _ _ _ => rfl, masks, fun _ => ?_, fun _ _ => ?_, fun _ _ => rfl⟩
    all_goals simp [runMixRows]
  | succ n ih =>
    let before := runMixRows s n
    let i : Fin 8 := ⟨n, by omega⟩
    have previous := ih (by omega)
    have data := previous.regs 10#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)
    have sp := previous.regs 2#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)
    have mode : mixColumnsEnabled before = mixColumnsEnabled s := by
      unfold mixColumnsEnabled
      rw [previous.regs 12#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)]
    have valid : mixColumnsEnabled before = true → MixPlaneSeparation (before.reg 10#5) (before.reg 2#5) := by
      rw [mode, data, sp]
      exact apart
    obtain ⟨memory, index, regs, pc⟩ := mix_row_cycle_effect before i previous.masks previous.index
    obtain ⟨written, temporary, stable⟩ := row_writes before (runMixRowCycle before) i previous.index memory
      (regs 10#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide))
      (regs 2#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide) (by decide)) valid
    have source : mixPlanes before 10#5 i = mixPlanes s 10#5 i := by
      rw [previous.data i, if_neg (Nat.lt_irrefl n)]
    refine ⟨?_, index, fun r keep count => (regs r keep count).trans (previous.regs r keep count),
      ⟨fun j => (regs _ (row_keeps_masks j).1 (row_keeps_masks j).2).trans (previous.masks.values j)⟩,
      ?_, ?_, ?_⟩
    · change (runMixRowCycle before).pc = _
      rw [pc, previous.pc, if_pos (show n < 8 by omega), BitVec.add_zero]
    · intro j
      change mixPlanes (runMixRowCycle before) 10#5 j = _
      rw [written, source, mode]
      by_cases current : j = i
      · subst j
        rw [if_pos rfl, if_pos (show i.val < n + 1 from Nat.lt_succ_self n)]
      · have other : j.val ≠ n := fun eq => current (Fin.ext eq)
        rw [if_neg current, previous.data j]
        by_cases old : j.val < n
        · rw [if_pos old, if_pos (show j.val < n + 1 by omega)]
        · rw [if_neg old, if_neg (show ¬j.val < n + 1 by omega)]
    · intro active j
      change mixPlanes (runMixRowCycle before) 2#5 j = _
      rw [temporary (mode.trans active), source]
      by_cases current : j = i
      · subst j
        rw [if_pos rfl, if_pos (show i.val < n + 1 from Nat.lt_succ_self n)]
      · have other : j.val ≠ n := fun eq => current (Fin.ext eq)
        rw [if_neg current, previous.scratch active j]
        by_cases old : j.val < n
        · rw [if_pos old, if_pos (show j.val < n + 1 by omega)]
        · rw [if_neg old, if_neg (show ¬j.val < n + 1 by omega)]
    · intro p outside
      have kept : OutsideMixWrites before p := ⟨by rw [data]; exact outside.data,
        fun active => by rw [sp]; exact outside.scratch (mode.symm.trans active)⟩
      exact (stable p kept).trans (previous.frame p outside)

end Crypto.AES128CTR.RISCV64
