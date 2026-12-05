import Proofs.BlsFpPow.X86ProductStage
import Proofs.BlsFpPow.X86TableLatch
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_memory frame_saved_outside)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView byteView_read64 Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (leaWord)

abbrev slotWords (c : Cpu) (s : Cpu) (i : Slot) : Crypto.BlsFpNeg.Words :=
  Crypto.BlsFpMul.X86_64.readLimbs s.mem (slot c i).base

def savedArea (s : Cpu) : Region := regionSlice (frame s) 888 48

def SavedIntact (incoming : Cpu) (m : Mem) : Prop := ReadSame m (pushedMemory incoming 6) (savedArea incoming)

theorem slot_saved_separate {base : Val} (c : Invocation base) (i : Slot) :
    (slot c.cpu i).Disjoint (savedArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.frame_valid
    (by change 64 + 48 * i.val + 48 ≤ 888; have := i.isLt; omega) (by change 888 + 48 ≤ 936; decide)

theorem child_saved_separate {base : Val} (c : Invocation base) :
    (multiplicationFrame c.cpu).Disjoint (savedArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.frame_valid (by change 0 + 64 ≤ 888; decide)
    (by change 888 + 48 ≤ 936; decide)

theorem saved_base (s : Cpu) : (savedArea s).base = savedBase s := by
  change (regionSlice (Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 936) 888 48).base = _
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem saved_area_valid {base : Val} (c : Invocation base) : (savedArea c.cpu).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 888 + 48 ≤ 936; decide)

private theorem capture_external {base : Val} (c : Invocation base) :
    OutsideFrame c.cpu (captureState c.cpu).mem := by
  let saved := regionSlice (frame c.cpu) 888 48
  have savedValid : saved.Valid := regionSlice_valid _ _ _ c.frame_valid (by decide : 888 + 48 ≤ 936)
  have start : saved.base = savedBase c.cpu := by
    change (regionSlice (Crypto.HMACSHA256.stackRegion (c.cpu.regs.get .rsp) 936) 888 48).base = _
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have savedWithin : ∀ p, saved.Contains p → (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ c.frame_valid (by decide : 888 + 48 ≤ 936)
  have pushed := (capture_effect c.cpu c.active).2.memory
  intro p outside
  have distance : 48 ≤ (p - savedBase c.cpu).toNat := by
    rw [← start]
    exact caller_outside_delta saved savedValid p (fun inside => outside (savedWithin p inside))
  rw [pushed]
  simpa only [frame_saved_memory] using frame_saved_outside .entry c.cpu p distance

theorem seed_preserves_byte {s t : Cpu} {src dst : Region} {length : Val}
    (copied : Seeded s t src dst length) (dstSize : dst.bytes = 48) (dstValid : dst.Valid)
    (p : Val) (apart : ¬dst.Contains p) : t.mem.read p = s.mem.read p := by
  have distance : 48 ≤ (p - dst.base).toNat := by
    rw [← dstSize]
    exact caller_outside_delta _ dstValid _ apart
  have same : (byteView t.mem).cells p = (byteView s.mem).cells p := by
    rw [copied.memory, writes_byteView]
    exact writeWords_outside _ _ _ _ _ distance
  exact read8_of_cell p same

theorem seed_saved_slot {base : Val} (c : Invocation base) {s t : Cpu} {src : Region}
    {d k : Slot} {length : Val} (copied : Seeded s t src (slot c.cpu d) length)
    (diff : (slot c.cpu d).Disjoint (slot c.cpu k)) :
    slotWords c.cpu t k = slotWords c.cpu s k := by
  have same : ReadSame t.mem s.mem (slot c.cpu k) := fun p h =>
    seed_preserves_byte copied rfl (slot_valid c d) p (fun hit => diff p ⟨hit, h⟩)
  exact read_words_eq same (slot_valid c k) (by change 48 ≤ 48; decide)

theorem seed_outside {base : Val} (c : Invocation base) {s t : Cpu} {src : Region}
    {d : Slot} {length : Val} (copied : Seeded s t src (slot c.cpu d) length)
    (prior : OutsideFrame c.cpu s.mem) : OutsideFrame c.cpu t.mem :=
  fun p outside => (seed_preserves_byte copied rfl (slot_valid c d) p (fun hit => outside (slot_in_frame c d hit))).trans (prior p outside)

theorem seed_preserves_saved {base : Val} (c : Invocation base) {s t : Cpu} {src dst : Region} {length : Val}
    (copied : Seeded s t src dst length) (size : dst.bytes = 48) (valid : dst.Valid)
    (separate : dst.Disjoint (savedArea c.cpu)) (prior : SavedIntact c.cpu s.mem) :
    SavedIntact c.cpu t.mem := by
  intro p inside
  exact (seed_preserves_byte copied size valid p (fun collision => separate p ⟨collision, inside⟩)).trans (prior p inside)

theorem seed_writes {s t : Cpu} {src dst : Region} {length : Val}
    (copied : Seeded s t src dst length) :
    Crypto.BlsFpMul.X86_64.readLimbs t.mem dst.base = Crypto.BlsFpMul.X86_64.readLimbs s.mem src.base := by
  have word (i : Fin 6) : t.mem.readSize .q (dst.base + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.readSize .q (src.base + BitVec.ofNat 64 (8 * i.val)) := by
    rw [byteView_read64, copied.memory, writes_byteView]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have first := word 0
  rw [show BitVec.ofNat 64 (8 * (0 : Fin 6).val) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at first
  have second : t.mem.readSize .q (dst.base + 8#64) = s.mem.readSize .q (src.base + 8#64) := word 1
  have third : t.mem.readSize .q (dst.base + 16#64) = s.mem.readSize .q (src.base + 16#64) := word 2
  have fourth : t.mem.readSize .q (dst.base + 24#64) = s.mem.readSize .q (src.base + 24#64) := word 3
  have fifth : t.mem.readSize .q (dst.base + 32#64) = s.mem.readSize .q (src.base + 32#64) := word 4
  have sixth : t.mem.readSize .q (dst.base + 40#64) = s.mem.readSize .q (src.base + 40#64) := word 5
  unfold Crypto.BlsFpMul.X86_64.readLimbs
  rw [first, second, third, fourth, fifth, sixth]

theorem seed_memory {base : Val} (c : Invocation base)
    (first : Seeded (captureState c.cpu) (oneSeed (captureState c.cpu)) (oneArea base) (slot c.cpu 1) 58#64)
    (second : Seeded (oneSeed (captureState c.cpu)) (seeded c.cpu) (baseArea c.cpu) (slot c.cpu 2) 92#64) :
    OutsideFrame c.cpu (seeded c.cpu).mem ∧
      (slotWords c.cpu (seeded c.cpu) 1).value = montgomeryOne ∧
      slotWords c.cpu (seeded c.cpu) 2 = Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (baseArea c.cpu).base ∧
      SavedIntact c.cpu (seeded c.cpu).mem := by
  have initial := capture_external c
  have afterOne := seed_outside c first initial
  have apart : (slot c.cpu 2).Disjoint (slot c.cpu 1) :=
    fun p h => slot_separate c 1 2 (by decide) p ⟨h.2, h.1⟩
  have oneSame := read_words_eq (initial.on c.stackOne) c.one.extent (by change 48 ≤ 48; decide)
  have baseSame := read_words_eq (afterOne.on c.stackInput) c.input.extent (by change 48 ≤ 48; decide)
  have saved : SavedIntact c.cpu (captureState c.cpu).mem := by
    rw [(capture_effect c.cpu c.active).2.memory]
    intro p _
    rfl
  have afterOneSaved := seed_preserves_saved c first rfl (slot_valid c 1) (slot_saved_separate c 1) saved
  have afterBoth := seed_preserves_saved c second rfl (slot_valid c 2) (slot_saved_separate c 2) afterOneSaved
  refine ⟨seed_outside c second afterOne, ?_, (seed_writes second).trans baseSame, afterBoth⟩
  have same := (seed_saved_slot c second apart).trans ((seed_writes first).trans oneSame)
  exact (congrArg Crypto.BlsFpNeg.Words.value same).trans c.oneMatch

structure TableInitResult (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  index : t.regs.get .r12 = 2#64
  cursor : t.regs.get .r13 = tableAddressAt (s.regs.get .rsp) 2
  kept : ∀ r, r ≠ .r12 → r ≠ .r13 → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 14#64
  memory : t.mem = s.mem
  active : t.ms = none

theorem table_init (s : Cpu) (live : s.ms = none) : TableInitResult s (execute tableInit s) := by
  let moved := step (leaWord .r13 .rsp 144#64 8) s
  have move := lea_word_effect s .r13 .rsp 144#64 8 live
  have next : moved.ms = none := (congrArg Cpu.ms move).trans live
  have set : step (setCounter 2#64) moved =
      {moved with regs := moved.regs.set .r12 2#64, rip := moved.rip + 6#64} := by
    rw [setCounter, step_mov_reg_imm _ _ _ next]
    rfl
  change TableInitResult s (step (setCounter 2#64) moved)
  rw [set, show moved = _ from move]
  constructor
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, tableAddressAt, BitVec.add_assoc, live]
  intro reg index cursor
  rw [Regs.get_set_ne _ _ _ _ (fun h => index h.symm), Regs.get_set_ne _ _ _ _ (fun h => cursor h.symm)]

end Crypto.BlsFpPow.X86_64
