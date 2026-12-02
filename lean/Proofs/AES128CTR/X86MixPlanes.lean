import Proofs.AES128CTR.X86MixRowLoop
import Proofs.AES128CTR.X86MixColumns

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ARM64.Imported (region_store_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (read64_write64)

structure MixPlaneSeparation (data scratch : Val) : Prop where
  dataOutside : ∀ i j k : Fin 8,
    8 ≤ (laneAddress data i + BitVec.ofNat 64 k.val - laneAddress scratch j).toNat
  scratchOutside : ∀ i j k : Fin 8,
    8 ≤ (laneAddress scratch i + BitVec.ofNat 64 k.val - laneAddress data j).toNat

def rowDataValue (columns : Bool) (value : Val) : Val :=
  let shifted := shiftRowsPlane value
  if columns then shifted ^^^ rotateOne shifted else shifted

def rowScratchValue (value : Val) : Val :=
  let shifted := shiftRowsPlane value
  let rotated := rotateOne shifted
  rotated ^^^ rotateTwo (shifted ^^^ rotated)

def mixColumnsEnabled (s : Cpu) : Bool := s.regs.get .rdx != 0#64

theorem mix_row_stores (s out : Cpu) (i : Fin 8) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (mem : out.mem = mixRowMemory s)
    (data : out.regs.get .rdi = s.regs.get .rdi) (scratch : out.regs.get .rsp = s.regs.get .rsp)
    (separate : mixColumnsEnabled s = true → MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp)) :
    (∀ j, readMixPlanes out .rdi j =
      if j = i then rowDataValue (mixColumnsEnabled s) (readMixPlanes s .rdi i) else readMixPlanes s .rdi j) ∧
    (mixColumnsEnabled s = true → ∀ j, readMixPlanes out .rsp j =
      if j = i then rowScratchValue (readMixPlanes s .rdi i) else readMixPlanes s .rsp j) := by
  have buffer := indexed_lane_address s .rdi i index
  have sp := indexed_lane_address s .rsp i index
  have row : rowPlane s = shiftRowsPlane (readMixPlanes s .rdi i) := by rw [rowPlane, buffer]; rfl
  have written : out.mem =
      (if mixColumnsEnabled s then s.mem.writeSize .q (laneAddress (s.regs.get .rsp) i) (rowScratchValue (readMixPlanes s .rdi i))
        else s.mem).writeSize .q (laneAddress (s.regs.get .rdi) i)
        (rowDataValue (mixColumnsEnabled s) (readMixPlanes s .rdi i)) := by
    rw [mem]
    unfold mixRowMemory
    rw [buffer, sp, rowPartial, rowDifference, row]
    by_cases last : s.regs.get .rdx = 0#64 <;> simp [mixColumnsEnabled, last, rowDataValue, rowScratchValue]
  have stackStep (j : Fin 8) (mode : mixColumnsEnabled s = true) :
      (s.mem.writeSize .q (laneAddress (s.regs.get .rsp) i) (rowScratchValue (readMixPlanes s .rdi i))).readSize .q
        (laneAddress (s.regs.get .rdi) j) = readMixPlanes s .rdi j :=
    read_word_outside_store _ _ _ _ ((separate mode).dataOutside j i)
  constructor
  · intro j
    unfold readMixPlanes
    rw [data, written]
    by_cases same : j = i
    · subst j
      rw [read64_write64, if_pos rfl]
      rfl
    · rw [read_other_plane _ _ _ _ _ same, if_neg same]
      cases mode : mixColumnsEnabled s
      · rfl
      · simpa only [mode, if_true] using stackStep j mode
  · intro mode j
    unfold readMixPlanes
    rw [scratch, written]
    have apart := (separate mode).scratchOutside j i
    simp only [mode, if_true]
    rw [read_word_outside_store _ _ _ _ apart]
    by_cases same : j = i
    · subst j
      rw [read64_write64, if_pos rfl]
      rfl
    · rw [read_other_plane _ _ _ _ _ same, if_neg same]

private def mixLiteralAddress (base : Val) (offset : Nat) : Val :=
  base + BitVec.ofNat 64 (literalsOffset + offset)

structure MixRowsMemory (base : Val) (s : Cpu) : Prop where
  separate : mixColumnsEnabled s = true → MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp)
  literalsOutsideData : ∀ offset < 136, 64 ≤ (mixLiteralAddress base offset - s.regs.get .rdi).toNat
  literalsOutsideScratch : mixColumnsEnabled s = true → ∀ offset < 136,
    64 ≤ (mixLiteralAddress base offset - s.regs.get .rsp).toNat

structure OutsideMixWrites (s : Cpu) (p : Val) : Prop where
  data : 64 ≤ (p - s.regs.get .rdi).toNat
  scratch : mixColumnsEnabled s = true → 64 ≤ (p - s.regs.get .rsp).toNat

private theorem row_keeps_byte (s : Cpu) (i : Fin 8) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (p : Val) (outside : OutsideMixWrites s p) : (mixRowMemory s).read p = s.mem.read p := by
  have fits : 8 * i.val + 8 ≤ 64 := by have := i.isLt; omega
  have data : 8 ≤ (p - mixIndexedAddress s .rdi).toNat := by
    rw [indexed_lane_address s .rdi i index]
    exact region_store_delta _ _ _ _ _ fits outside.data
  unfold mixRowMemory
  rw [store64_outside _ _ _ _ data]
  by_cases finalRound : s.regs.get .rdx = 0#64
  · rw [if_pos finalRound]
  · rw [if_neg finalRound]
    have active : mixColumnsEnabled s = true := by simp [mixColumnsEnabled, finalRound]
    apply store64_outside
    rw [indexed_lane_address s .rsp i index]
    exact region_store_delta _ _ _ _ _ fits (outside.scratch active)

private theorem mix_literal_words (base : Val) {m before : Mem}
    (bytes : ∀ i < 136, m.read (mixLiteralAddress base i) = before.read (mixLiteralAddress base i))
    (offset : Nat) (within : offset + 8 ≤ 136) :
    m.readSize .q (mixLiteralAddress base offset) = before.readSize .q (mixLiteralAddress base offset) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have addr : mixLiteralAddress base offset + BitVec.ofNat 64 j = mixLiteralAddress base (offset + j) := by
    simp only [mixLiteralAddress, BitVec.ofNat_add, BitVec.add_assoc]
  rw [addr]
  exact bytes _ (by omega)

theorem row_masks_preserved (base : Val) {m before : Mem}
    (bytes : ∀ i < 136, m.read (mixLiteralAddress base i) = before.read (mixLiteralAddress base i))
    (rows : ShiftRowsLiterals base before) : ShiftRowsLiterals base m := by
  refine ⟨(mix_literal_words base bytes 96 (by decide)).trans rows.zero, ?_⟩
  intro i
  have fit : 8 * i.val + 8 ≤ 136 := by have := i.isLt; omega
  exact (mix_literal_words base bytes (8 * i.val) fit).trans (rows.shifted i)

theorem rotation_masks_preserved (base : Val) {m before : Mem}
    (bytes : ∀ i < 136, m.read (mixLiteralAddress base i) = before.read (mixLiteralAddress base i))
    (rotations : RotationLiterals base before) : RotationLiterals base m :=
  ⟨(mix_literal_words base bytes 104 (by decide)).trans rotations.oneLow,
    (mix_literal_words base bytes 112 (by decide)).trans rotations.oneHigh,
    (mix_literal_words base bytes 120 (by decide)).trans rotations.twoLow,
    (mix_literal_words base bytes 128 (by decide)).trans rotations.twoHigh⟩

def runMixRows (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => mixRowCycle (runMixRows s n)

structure MixRowsProgress (base : Val) (initial out : Cpu) (n : Nat) : Prop where
  pc : out.rip = mixPC base (if n < 8 then 6 else 0xd5)
  index : out.regs.get .rcx = BitVec.ofNat 64 n
  live : out.ms = none
  regs : ∀ r, keepRowRegister r → r ≠ .rcx → out.regs.get r = initial.regs.get r
  data : ∀ i : Fin 8, readMixPlanes out .rdi i =
    if i.val < n then rowDataValue (mixColumnsEnabled initial) (readMixPlanes initial .rdi i) else readMixPlanes initial .rdi i
  scratch : mixColumnsEnabled initial = true → ∀ i : Fin 8, readMixPlanes out .rsp i =
    if i.val < n then rowScratchValue (readMixPlanes initial .rdi i) else readMixPlanes initial .rsp i
  literals : ∀ i < 136, out.mem.read (mixLiteralAddress base i) = initial.mem.read (mixLiteralAddress base i)
  frame : ∀ p, OutsideMixWrites initial p → out.mem.read p = initial.mem.read p

attribute [local irreducible] mixRowCycle

set_option maxRecDepth 8192 in
theorem mix_rows_effect (base : Val) (s : Cpu) (n : Nat) (bound : n ≤ 8) (live : s.ms = none)
    (pc : s.rip = mixPC base 6) (count : s.regs.get .rcx = 0#64)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (skip : canonical (mixPC base 0xc6) = true) (loop : canonical (mixPC base 6) = true)
    (access : MixRowsMemory base s) : MixRowsProgress base s (runMixRows s n) n := by
  induction n with
  | zero =>
    exact ⟨pc, count, live, fun _ _ _ => rfl, fun i => by simp [runMixRows],
      fun _ i => by simp [runMixRows], fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let before := runMixRows s n
    let i : Fin 8 := ⟨n, by omega⟩
    have prior := ih (by omega)
    have start : before.rip = mixPC base 6 := by simpa only [if_pos (show n < 8 by omega)] using prior.pc
    have data : before.regs.get .rdi = s.regs.get .rdi := prior.regs _ (by decide) (by decide)
    have scratch : before.regs.get .rsp = s.regs.get .rsp := prior.regs _ (by decide) (by decide)
    have mode : mixColumnsEnabled before = mixColumnsEnabled s := by
      unfold mixColumnsEnabled
      rw [prior.regs .rdx (by decide) (by decide)]
    have grants : MixRowsMemory base before := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mode, data, scratch]
        exact access.separate
      · rw [data]
        exact access.literalsOutsideData
      · rw [mode, scratch]
        exact access.literalsOutsideScratch
    obtain ⟨memory, active, next, kept, cursor⟩ := mix_row_cycle_effect before base i prior.live start prior.index
      (row_masks_preserved base prior.literals rows) (rotation_masks_preserved base prior.literals rotations) skip loop
    obtain ⟨words, temp⟩ := mix_row_stores before (mixRowCycle before) i prior.index memory
      (kept _ (by decide) (by decide)) (kept _ (by decide) (by decide)) grants.separate
    have untouched : readMixPlanes before .rdi i = readMixPlanes s .rdi i := by
      rw [prior.data i, if_neg (Nat.lt_irrefl n)]
    have stable (p : Val) (outside : OutsideMixWrites s p) : (mixRowCycle before).mem.read p = s.mem.read p := by
      rw [memory]
      have region : OutsideMixWrites before p := ⟨by rw [data]; exact outside.data,
        fun enabled => by rw [scratch]; exact outside.scratch (mode.symm.trans enabled)⟩
      exact (row_keeps_byte before i prior.index p region).trans (prior.frame p outside)
    refine ⟨cursor, next, active, fun r wanted other => (kept r wanted other).trans (prior.regs r wanted other),
      ?_, ?_, ?_, stable⟩
    · intro j
      change readMixPlanes (mixRowCycle before) .rdi j = _
      rw [words, untouched, mode]
      by_cases written : j = i
      · subst j
        rw [if_pos rfl, if_pos (show i.val < n + 1 by exact Nat.lt_succ_self n)]
      · have other : j.val ≠ n := fun eq => written (Fin.ext eq)
        rw [if_neg written, prior.data j]
        by_cases previous : j.val < n
        · rw [if_pos previous, if_pos (show j.val < n + 1 by omega)]
        · rw [if_neg previous, if_neg (show ¬j.val < n + 1 by omega)]
    · intro enabled j
      change readMixPlanes (mixRowCycle before) .rsp j = _
      rw [temp (mode.trans enabled), untouched]
      by_cases written : j = i
      · subst j
        rw [if_pos rfl, if_pos (show i.val < n + 1 by exact Nat.lt_succ_self n)]
      · have other : j.val ≠ n := fun eq => written (Fin.ext eq)
        rw [if_neg written, prior.scratch enabled j]
        by_cases previous : j.val < n
        · rw [if_pos previous, if_pos (show j.val < n + 1 by omega)]
        · rw [if_neg previous, if_neg (show ¬j.val < n + 1 by omega)]
    · intro offset within
      exact stable _ ⟨access.literalsOutsideData offset within, fun enabled => access.literalsOutsideScratch enabled offset within⟩

end Crypto.AES128CTR.X86_64
