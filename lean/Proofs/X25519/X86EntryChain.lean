import Proofs.X25519.X86EntryMemory
import Proofs.X25519.X86Loop

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells read_store storeWords_eq)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X25519.Ladder.ARM64 (initialFieldMemory initialized_field_memory scalar_survives_initialization)

def afterScalar (s : Cpu) := execute loadScalar s
def afterCoordinate (s : Cpu) := execute loadCoordinate (afterScalar s)
def afterInput (s : Cpu) := execute initializePoints (afterCoordinate s)

def scalarWords (s : Cpu) : Words := memoryWords s (s.regs.get .rdi)
def coordinateWords (s : Cpu) : Words := memoryWords s (s.regs.get .rsi)

structure InputEntry (s : Cpu) : Prop where
  stack : (afterInput s).regs.get .rsp = s.regs.get .rsp
  pc : (afterInput s).rip = s.rip + 214#64
  destination : (afterInput s).regs.get .rbp = s.regs.get .rdx
  index : (afterInput s).regs.get .r12 = 254
  previous : (afterInput s).regs.get .r13 = 0
  live : (afterInput s).ms = none
  memory : byteView (afterInput s).mem = initialFieldMemory
    (storeWords (byteView s.mem) (s.regs.get .rsp) (clampWords (scalarWords s)))
    (s.regs.get .rsp) (coordinateWords s)

theorem input_entry (s : Cpu) (live : s.ms = none)
    (scalarOutside : SourceOutside (s.regs.get .rdi) (s.regs.get .rsp))
    (coordinateOutside : CoordinateOutside s)
    (coordinateApart : ∀ j < 32, 32 ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - s.regs.get .rsp).toNat) :
    InputEntry s := by
  let a := afterScalar s
  let b := afterCoordinate s
  let c := afterInput s
  have scalar : ScalarEntryEffect s a := scalar_entry s live scalarOutside
  have safe : CoordinateOutside a := by
    intro i j k
    simpa only [scalar.coordinate, scalar.stack] using coordinateOutside i j k
  have coordinate : CoordinateEntry a b := coordinate_entry a scalar.live safe
  have points : PointEntry b c := point_entry b coordinate.live
  have stackB : b.regs.get .rsp = a.regs.get .rsp := by
    rw [coordinate.registers, Regs.get_set_ne _ _ _ _ (by decide)]
  have stackC : c.regs.get .rsp = b.regs.get .rsp := by
    rw [points.registers, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide),
      Regs.get_set_ne _ _ _ _ (by decide)]
  have unaffected : memoryWords a (a.regs.get .rsi) = coordinateWords s := by
    rw [words_byteView, coordinateWords, words_byteView, scalar.coordinate]
    apply readWords_of_cells
    intro j bound
    rw [scalar.memory, storeWords_eq]
    exact writeWords_outside _ _ _ _ _ (coordinateApart j bound)
  refine ⟨stackC.trans (stackB.trans scalar.stack), ?_, ?_, ?_, ?_, points.live, ?_⟩
  · change c.rip = _
    rw [points.pc, coordinate.pc, scalar.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change c.regs.get .rbp = _
    rw [points.registers, coordinate.registers]
    simpa (config := {decide := true}) only [Regs.get_set_ne] using scalar.destination
  · change c.regs.get .r12 = _
    rw [points.registers, Regs.get_set_same]
  · change c.regs.get .r13 = _
    rw [points.registers, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same]
  · change byteView c.mem = _
    rw [points.memory, point_image, coordinate.memory, coordinate_image,
      stackB, scalar.stack, scalar.memory, unaffected]
    rfl

theorem InputEntry.initialized {s : Cpu} (entry : InputEntry s) :
    Initialized (coordinateWords s).bytes (fieldImage (afterInput s)) := by
  unfold fieldImage
  rw [entry.stack, entry.memory]
  exact initialized_field_memory _ _ _

private theorem word_at_address (m : Arm64.Memory) (p : Val) (i : Fin 4) :
    wordAt (readWords m p) i = m.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have bound := i.isLt; omega
  rcases cases with h | h | h | h <;>
    simp (config := {decide := true}) only [wordAt, h, readWords, Nat.reduceMul,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero]

theorem InputEntry.scalar_word {s : Cpu} (entry : InputEntry s) (j : Fin 4) :
    (afterInput s).mem.readSize .q ((afterInput s).regs.get .rsp + BitVec.ofNat 64 (8 * j.val)) =
      scalarLimb (decodeScalar (scalarWords s).bytes) j.val := by
  rw [byteView_read64, entry.stack, entry.memory, clampWords_limb, ← word_at_address]
  have preserved := scalar_survives_initialization
    (storeWords (byteView s.mem) (s.regs.get .rsp) (clampWords (scalarWords s)))
    (s.regs.get .rsp) (coordinateWords s)
  rw [preserved, read_store]

theorem InputEntry.loop_start {base : Val} {authority : Authority} {s : Cpu} (entry : InputEntry s)
    (pc : s.rip = base + 17#64) (ready : WorkReady base authority (afterInput s)) :
    LoopStart base authority (decodeScalar (scalarWords s).bytes) 254 false (afterInput s) := by
  refine ⟨?_, entry.index, entry.previous, ready, entry.scalar_word⟩
  rw [entry.pc, pc, BitVec.add_assoc]
  rfl

end Crypto.X25519.Ladder.X86_64
