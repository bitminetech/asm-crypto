import Proofs.BlsFpMul.ARMStandardSerial
import Proofs.BlsFpFromBytes.ARMStandardPrepared

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.BlsFpCanonical.ARM64 (locals)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_canRead writeWords_canWrite writeWords_outside writeWords_word)

abbrev leaf := Crypto.BlsFpMul.ARM64.StagedOperands

def leafFrame (s : State) : Region := slice (stackRegion s) 0 32
def literalRegion (s : State) : Region := slice (stackRegion s) 32 48

theorem leaf_valid {base : Word} (c : Invocation base) : (leafFrame c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 176; decide) (by decide)

theorem literal_valid {base : Word} (c : Invocation base) : (literalRegion c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 176; decide) (by decide)

theorem leaf_inside {base : Word} (c : Invocation base) (p : Word) :
    (leafFrame c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 176; decide) (by decide) p

theorem literal_inside {base : Word} (c : Invocation base) (p : Word) :
    (literalRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 176; decide) (by decide) p

theorem literal_base (s : State) : (literalRegion s).base = locals s := (local_address s).symm

theorem child_stack {base : Word} {c : Invocation base} (ready : CallReady c) :
    Crypto.BlsFpMul.ARM64.frameAddress (called c.cpu) = (leafFrame c.cpu).base := by
  rw [Crypto.BlsFpMul.ARM64.frameAddress, ready.stack, local_address]
  simp [leafFrame, slice, BitVec.add_sub_cancel]

private theorem word_reads (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (fits : 48 ≤ r.bytes) (read : ∀ p, r.Contains p → m.canRead p 1 = true) :
    Crypto.BlsFpMul.ARM64.TableReads m r.base := by
  have word (off : Nat) (width : off + 8 ≤ 48) :=
    caller_region_read m r valid read off 8 (width.trans fits)
  exact ⟨by simpa using word 0 (by decide), word 8 (by decide), word 16 (by decide),
    word 24 (by decide), word 32 (by decide), word 40 (by decide)⟩

private theorem apart_of_disjoint (a b : Region) (validA : a.Valid) (validB : b.Valid)
    (disjoint : a.Disjoint b) : Crypto.BlsFpMul.ARM64.apart a.base a.bytes b.base b.bytes := by
  intro i inRange
  exact caller_outside_delta _ validA _ (fun hit =>
    disjoint _ ⟨hit, caller_region_contains_offset _ validB _ inRange⟩)

theorem CallReady.frame {base : Word} {c : Invocation base} (ready : CallReady c) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) : (called c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have away : ¬ (literalRegion c.cpu).Contains p := fun hit => outside (literal_inside c p hit)
  have past : 48 ≤ (p - locals c.cpu).toNat := by
    rw [← literal_base]
    exact caller_outside_delta _ (literal_valid c) p away
  rw [ready.memory, writeWords, writeWords_outside _ _ _ _ _ past]
  exact frame_keeps c p outside

theorem CallReady.readWord {base : Word} {c : Invocation base} (ready : CallReady c)
    (r : Region) (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) (off : Nat)
    (fits : off + 8 ≤ r.bytes) :
    (called c.cpu).mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply ready.frame
  intro touches
  apply apart _ ⟨touches, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by have := i.isLt; omega)

theorem CallReady.readBlock {base : Word} {c : Invocation base} (ready : CallReady c)
    (r : Region) (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) (fits : 48 ≤ r.bytes) :
    readWords (called c.cpu).mem r.base = readWords c.cpu.mem r.base := by
  have word (off : Nat) (bound : off + 8 ≤ 48) := ready.readWord r valid apart off (bound.trans fits)
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  have w8 : (called c.cpu).mem.read64 (r.base + (8 : Word)) =
      c.cpu.mem.read64 (r.base + (8 : Word)) := word 8 (by decide)
  have w16 : (called c.cpu).mem.read64 (r.base + (16 : Word)) =
      c.cpu.mem.read64 (r.base + (16 : Word)) := word 16 (by decide)
  have w24 : (called c.cpu).mem.read64 (r.base + (24 : Word)) =
      c.cpu.mem.read64 (r.base + (24 : Word)) := word 24 (by decide)
  have w32 : (called c.cpu).mem.read64 (r.base + (32 : Word)) =
      c.cpu.mem.read64 (r.base + (32 : Word)) := word 32 (by decide)
  have w40 : (called c.cpu).mem.read64 (r.base + (40 : Word)) =
      c.cpu.mem.read64 (r.base + (40 : Word)) := word 40 (by decide)
  unfold readWords
  rw [low, w8, w16, w24, w32, w40]

theorem CallReady.literal {base : Word} {c : Invocation base} (ready : CallReady c) :
    readWords (called c.cpu).mem (locals c.cpu) =
      reverseWords (readWords c.cpu.mem (inputRegion c.cpu).base) := by
  let value := reverseWords (readWords c.cpu.mem (inputRegion c.cpu).base)
  have word (i : Fin 6) : (called c.cpu).mem.read64 (locals c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.BlsFpNeg.ARM64.nthWord value i.val := by
    rw [ready.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  have f := word 4
  have g := word 5
  change readWords (called c.cpu).mem (locals c.cpu) = value
  simp [Crypto.BlsFpNeg.ARM64.nthWord] at a b d e f g
  change Words.mk ((called c.cpu).mem.read64 (locals c.cpu))
    ((called c.cpu).mem.read64 (locals c.cpu + 8#64))
    ((called c.cpu).mem.read64 (locals c.cpu + 16#64))
    ((called c.cpu).mem.read64 (locals c.cpu + 24#64))
    ((called c.cpu).mem.read64 (locals c.cpu + 32#64))
    ((called c.cpu).mem.read64 (locals c.cpu + 40#64)) = value
  rw [a, b, d, e, f, g]

theorem CallReady.operands {base : Word} {c : Invocation base} (ready : CallReady c) : leaf (called c.cpu) := by
  have pool : Crypto.BlsFpMul.ARM64.stagedTableAddress (called c.cpu) = (constantsRegion base).base := by
    rw [Crypto.BlsFpMul.ARM64.stagedTableAddress, ready.code]
    rfl
  have frame := child_stack ready
  have localInput : (called c.cpu).readReg64 .x0 = (literalRegion c.cpu).base := ready.src.trans (literal_base _).symm
  have constantsSeparate : (stackRegion c.cpu).Disjoint (constantsRegion base) :=
    fun p hit => c.separated p (.inl hit.1) (.inr (.inr (.inl hit.2)))
  have radixSeparate : (stackRegion c.cpu).Disjoint (radixRegion base) :=
    fun p hit => c.separated p (.inl hit.1) (.inr (.inr (.inr (.inl hit.2))))
  have readPool p (inside : (constantsRegion base).Contains p) := ready.canRead (c.readConstants p inside)
  have readRadix p (inside : (radixRegion base).Contains p) := ready.canRead (c.readRadix p inside)
  have readLeaf p (inside : (leafFrame c.cpu).Contains p) := ready.canRead (c.readStack p (leaf_inside c p inside))
  have writeLeaf p (inside : (leafFrame c.cpu).Contains p) := ready.canWrite (c.writeStack p (leaf_inside c p inside))
  have readLocal p (inside : (literalRegion c.cpu).Contains p) := ready.canRead (c.readStack p (literal_inside c p inside))
  have writeOut p (inside : (outputRegion c.cpu).Contains p) := ready.canWrite (c.writeOutput p inside)
  have rightRead := word_reads _ _ c.radixValid (Nat.le_refl 48) readRadix
  constructor
  · rw [localInput]
    exact word_reads _ _ (literal_valid c) (Nat.le_refl 48) readLocal
  · intro offset member
    rw [ready.data]
    simp only [Crypto.BlsFpMul.ARM64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · change (called c.cpu).mem.canRead ((radixRegion base).base + 0#64) 8 = true
      simpa only [BitVec.add_zero] using rightRead.first
    · exact rightRead.second
    · exact rightRead.third
    · exact rightRead.fourth
    · exact rightRead.fifth
    · exact rightRead.sixth
  · rw [ready.data]
    change (readWords (called c.cpu).mem (radixRegion base).base).value < Crypto.BlsFpNeg.modulus
    rw [ready.readBlock _ c.radixValid radixSeparate (Nat.le_refl 48), c.radixMatch]
    exact radixSquared_valid
  · rw [pool]
    exact word_reads _ _ c.constantsValid (by change 48 ≤ 56; decide) readPool
  · rw [pool]
    exact caller_region_read _ _ c.constantsValid readPool 48 8 (by change 56 ≤ 56; decide)
  · rw [pool, ready.readWord _ c.constantsValid constantsSeparate 48 (by change 56 ≤ 56; decide)]
    exact c.inverseMatch
  · rw [pool]
    change readWords (called c.cpu).mem (constantsRegion base).base = Crypto.BlsFpNeg.modulusWords
    exact (ready.readBlock _ c.constantsValid constantsSeparate (by change 48 ≤ 56; decide)).trans c.constantsMatch
  · intro i
    rw [ready.dst]
    exact caller_region_write _ _ c.outputValid writeOut _ _ (by have := i.isLt; change i.val * 8 + 8 ≤ 48; omega)
  · rw [frame]
    simpa [leafFrame, slice] using c.leafAligned
  · intro i
    rw [frame]
    exact caller_region_read _ _ (leaf_valid c) readLeaf _ _ (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  · intro i
    rw [frame]
    exact caller_region_write _ _ (leaf_valid c) writeLeaf _ _ (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  · rw [frame, localInput]
    exact apart_of_disjoint _ _ (leaf_valid c) (literal_valid c)
      (slices_disjoint (stackRegion c.cpu) 0 32 32 48 c.stackValid (by decide) (by change _ ≤ 176; decide) (by decide) (by decide))
  · rw [frame, ready.data]
    exact apart_of_disjoint _ _ (leaf_valid c) c.radixValid (fun p h => radixSeparate p ⟨leaf_inside c p h.1, h.2⟩)
  · rw [frame, pool]
    exact apart_of_disjoint _ _ (leaf_valid c) c.constantsValid (fun p h => constantsSeparate p ⟨leaf_inside c p h.1, h.2⟩)
  · rw [frame, ready.dst]
    exact apart_of_disjoint _ _ c.outputValid (leaf_valid c) (fun p h => c.stackOutput p ⟨leaf_inside c p h.2, h.1⟩)

def multiplied (s : State) := runDecoded Crypto.BlsFpMul.ARM64.stagedCode (called s)

private theorem nativeResult {base : Word} {c : Invocation base} (ready : CallReady c) :
    ∃ result : Words,
      result.value = Crypto.BlsFpMul.referenceValue
        (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x0)).value
        (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x1)).value ∧
      (multiplied c.cpu).mem = writeWords (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu))
        ((called c.cpu).readReg64 .x2) result ∧
      (multiplied c.cpu).pc = (called c.cpu).readReg64 .lr ∧
      (multiplied c.cpu).sp = (called c.cpu).sp ∧
      (multiplied c.cpu).status = (called c.cpu).status := by
  unfold multiplied
  obtain ⟨w, value, memory, pc, sp, status, _⟩ :=
    Crypto.BlsFpMul.ARM64.staged_serial (called c.cpu) ready.operands
  exact ⟨w, value, memory, pc, sp, status⟩

attribute [local irreducible] called multiplied reference

private theorem decodedResult {base : Word} {c : Invocation base} (ready : CallReady c)
    (valid : c.valid) (output : Words)
    (value : output.value = Crypto.BlsFpMul.referenceValue
      (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x0)).value
      (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x1)).value) :
    reference c.bytes = some output.bytes := by
  have separate : (stackRegion c.cpu).Disjoint (radixRegion base) :=
    fun p hit => c.separated p (.inl hit.1) (.inr (.inr (.inr (.inl hit.2))))
  rw [ready.src, ready.data, ready.literal, ready.readBlock _ c.radixValid separate (Nat.le_refl 48),
    c.radixMatch, ← input_words_value] at value
  have encoded : output.bytes = toLE 48 output.value := by rw [← ofLE_words, toLE_ofLE]
  rw [reference_valid c.bytes valid, encoded, value]
  rfl

theorem CallReady.multiply {base : Word} {c : Invocation base} (ready : CallReady c) (valid : c.valid) :
    ∃ output : Words, (multiplied c.cpu).mem = writeWords
        (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output ∧
      reference c.bytes = some output.bytes ∧
      (multiplied c.cpu).pc = base + 144#64 ∧
      (multiplied c.cpu).sp = locals c.cpu ∧ (multiplied c.cpu).status = .Running := by
  obtain ⟨output, value, memory, pc, sp, live⟩ := nativeResult ready
  exact ⟨output, memory.trans (congrArg (fun p => writeWords _ p output) ready.dst),
    decodedResult ready valid output value, pc.trans ready.link, sp.trans ready.stack, live.trans ready.live⟩

end Crypto.BlsFpFromBytes.StandardARM64
