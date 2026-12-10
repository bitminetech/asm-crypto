import Proofs.BlsFpMul.ARMStandardAuthority
import Proofs.BlsFpCanonical.ARMStandardPrepared

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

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

theorem CallReady.operands {base : Word} {c : Invocation base} (ready : CallReady c) : leaf (called c.cpu) := by
  have pool : Crypto.BlsFpMul.ARM64.stagedTableAddress (called c.cpu) = (constantsRegion base).base := by
    rw [Crypto.BlsFpMul.ARM64.stagedTableAddress, ready.code]
    rfl
  have frame := child_stack ready
  have buffer : (called c.cpu).readReg64 .x1 = (literalRegion c.cpu).base := ready.data.trans (literal_base _).symm
  have readInput p (inside : (inputRegion c.cpu).Contains p) := ready.canRead (c.readInput p inside)
  have readPool p (inside : (constantsRegion base).Contains p) := ready.canRead (c.readConstants p inside)
  have readLeaf p (inside : (leafFrame c.cpu).Contains p) := ready.canRead (c.readStack p (leaf_inside c p inside))
  have writeLeaf p (inside : (leafFrame c.cpu).Contains p) := ready.canWrite (c.writeStack p (leaf_inside c p inside))
  have readOne p (inside : (literalRegion c.cpu).Contains p) := ready.canRead (c.readStack p (literal_inside c p inside))
  have writeOut p (inside : (outputRegion c.cpu).Contains p) := ready.canWrite (c.writeOutput p inside)
  have rightRead := word_reads _ _ (literal_valid c) (by change 48 ≤ 48; decide) readOne
  constructor
  · rw [ready.src]
    exact word_reads _ _ c.inputValid (by change 48 ≤ 48; decide) readInput
  · intro offset member
    rw [buffer]
    simp only [Crypto.BlsFpMul.ARM64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · change (called c.cpu).mem.canRead ((literalRegion c.cpu).base + 0#64) 8 = true
      simpa only [BitVec.add_zero] using rightRead.first
    · exact rightRead.second
    · exact rightRead.third
    · exact rightRead.fourth
    · exact rightRead.fifth
    · exact rightRead.sixth
  · rw [ready.data]
    change (readWords (called c.cpu).mem (locals c.cpu)).value < Crypto.BlsFpNeg.modulus
    rw [ready.literal]
    decide +kernel
  · rw [pool]
    exact word_reads _ _ c.constantsValid (by change 48 ≤ 56; decide) readPool
  · rw [pool]
    exact caller_region_read _ _ c.constantsValid readPool 48 8 (by change 56 ≤ 56; decide)
  · rw [pool, ready.readWord _ c.constantsValid c.stackConstants 48 (by change 56 ≤ 56; decide)]
    exact c.inverseMatch
  · rw [pool]
    change readWords (called c.cpu).mem (constantsRegion base).base = Crypto.BlsFpNeg.modulusWords
    exact (ready.readBlock _ c.constantsValid c.stackConstants (by change 48 ≤ 56; decide)).trans c.constantsMatch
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
  · rw [frame, ready.src]
    exact apart_of_disjoint _ _ (leaf_valid c) c.inputValid (fun p h => c.stackInput p ⟨leaf_inside c p h.1, h.2⟩)
  · rw [frame, buffer]
    exact apart_of_disjoint _ _ (leaf_valid c) (literal_valid c)
      (slices_disjoint (stackRegion c.cpu) 0 32 32 48 c.stackValid (by decide) (by change _ ≤ 176; decide) (by decide) (by decide))
  · rw [frame, pool]
    exact apart_of_disjoint _ _ (leaf_valid c) c.constantsValid (fun p h => c.stackConstants p ⟨leaf_inside c p h.1, h.2⟩)
  · rw [frame, ready.dst]
    exact apart_of_disjoint _ _ c.outputValid (leaf_valid c) (fun p h => c.stackOutput p ⟨leaf_inside c p h.2, h.1⟩)

def multiplied (s : State) := runDecoded Crypto.BlsFpMul.ARM64.stagedCode (called s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem CallReady.multiply {base : Word} {c : Invocation base} (ready : CallReady c) :
    ∃ output : Words, (multiplied c.cpu).mem = writeWords
        (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output ∧
      output.bytes = referenceBytes (readWords c.cpu.mem (inputRegion c.cpu).base).bytes ∧
      (multiplied c.cpu).pc = base + 60#64 ∧
      (multiplied c.cpu).sp = locals c.cpu ∧ (multiplied c.cpu).status = .Running := by
  obtain ⟨output, value, memory, pc, sp, live, _, _, _, _⟩ := Crypto.BlsFpMul.ARM64.staged_serial _ ready.operands
  refine ⟨output, memory.trans (congrArg (fun p => writeWords _ p output) ready.dst), ?_,
    pc.trans ready.link, sp.trans ready.stack, live.trans ready.live⟩
  have bytes := Crypto.BlsFpMul.ARM64.reference_bytes _ _ _ value
  change output.bytes = Crypto.BlsFpMul.referenceBytes
    (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x0)).bytes
    (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x1)).bytes at bytes
  rw [ready.src, ready.data, ready.literal,
    ready.readBlock _ c.inputValid c.stackInput (by change 48 ≤ 48; decide)] at bytes
  have one : (⟨1, 0, 0, 0, 0, 0⟩ : Words).bytes = EthLib.Base.ByteOrder.toLE 48 1 := rfl
  rw [one] at bytes
  exact bytes.trans (multiply_one _ (by rw [ofLE_words]; exact c.inputCanonical))

theorem CallReady.multiply_status {base : Word} {c : Invocation base} (ready : CallReady c) :
    (multiplied c.cpu).readReg64 .x0 = 0 := by
  obtain ⟨_, _, _, _, _, _, zero, _, _, _, _⟩ :=
    Crypto.BlsFpMul.ARM64.staged_serial _ ready.operands
  exact zero

end Crypto.BlsFpCanonical.ARM64.StandardCall
