import Proofs.Secp256k1PointDouble.ARMInvocation

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_read runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs ReadBlock WriteBlock)

set_option maxRecDepth 17500
set_option maxHeartbeats 8500000

private theorem triple_fits (i : Fin 3) : 32 * i.val + 32 ≤ 96 := by omega

theorem open_input_frame {base : BitVec 64} {s t : State} {events} (c : Invocation base s)
    (run : LinkedExecution (imageAt base) s events t) (state : Opened (base := base) s t) : InputFrame t := by
  have source (i : Fin 3) : initialCoordinate t i = regionSlice (inputBuffer s) (32 * i.val) 32 := by
    simp [initialCoordinate, regionSlice, inputBuffer, state.input]
  have target (i : Fin 3) : initialLocal t i = regionSlice (stackBuffer s) (32 * i.val) 32 := by
    simp [initialLocal, regionSlice, stackBuffer, state.stack]
  have targetFits (i : Fin 3) : 32 * i.val + 32 ≤ (stackBuffer s).bytes := by
    change _ ≤ 384
    have := triple_fits i
    omega
  constructor
  · intro i
    rw [source]
    exact regionSlice_valid _ _ _ c.input.valid (triple_fits i)
  · intro i
    rw [target]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (targetFits i)
  · intro i
    rw [source]
    exact read_block t.mem (inputBuffer s) (retains_readable run _ c.input) _ (triple_fits i)
  · intro i
    rw [target]
    exact write_block t.mem (stackBuffer s) (retains_writable run _ c.stackWrite) _ (targetFits i)
  · intro i j
    rw [target, source]
    exact disjoint_subsets c.stackInput
      (regionSlice_inside _ _ _ c.stackWrite.valid (targetFits i))
      (regionSlice_inside _ _ _ c.input.valid (triple_fits j))
  · intro i j different
    rw [target, target]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => different (Fin.ext h)) with h | h
    · exact regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by omega) (targetFits j)
    · intro p overlap
      exact regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by omega) (targetFits i) p ⟨overlap.2, overlap.1⟩

private theorem saved_area_base (s : State) : (saveArea s).base = s.sp - 96#64 := by
  change s.sp - 384#64 + 288#64 = _
  bv_omega

theorem open_keeps_shared {base : BitVec 64} {s t : State} (c : Invocation base s)
    (opened : Opened (base := base) s t) (b : Region) (apart : (stackBuffer s).Disjoint b)
    (p : BitVec 64) (inside : b.Contains p) : t.mem.cells p = s.mem.cells p := by
  have valid : (saveArea s).Valid := regionSlice_valid _ _ _ c.stackWrite.valid (by change 288 + 96 ≤ 384; decide)
  have outside : ¬(saveArea s).Contains p := by
    intro overlaps
    exact apart p ⟨regionSlice_inside _ _ _ c.stackWrite.valid (by change 288 + 96 ≤ 384; decide) p overlaps, inside⟩
  have distance := caller_outside_delta _ valid p outside
  rw [saved_area_base] at distance
  rw [opened.memory, frameMem]
  exact writeWords_outside _ _ _ 12 _ distance

theorem copied_keeps_shared {base : BitVec 64} {s : State} {events} (c : Invocation base s)
    (opened : Opened (base := base) s (openFrame s))
    (opening : LinkedExecution (imageAt base) s events (openFrame s))
    (b : Region) (apart : (stackBuffer s).Disjoint b)
    (p : BitVec 64) (inside : b.Contains p) :
    (runDecoded copyInput (openFrame s)).mem.cells p = s.mem.cells p := by
  have frame := open_input_frame c opening opened
  have separate (i : Fin 3) : ¬(initialLocal (openFrame s) i).Contains p := by
    have shape : initialLocal (openFrame s) i = regionSlice (stackBuffer s) (32 * i.val) 32 := by
      simp [initialLocal, stackBuffer, regionSlice, opened.stack]
    rw [shape]
    intro hit
    have fits : 32 * i.val + 32 ≤ (stackBuffer s).bytes := by
      change _ ≤ 384
      have := triple_fits i
      omega
    exact apart p ⟨regionSlice_inside _ _ _ c.stackWrite.valid fits p hit, inside⟩
  exact (input_keeps_outside _ frame p separate).trans (open_keeps_shared c opened b apart p inside)

def slotArea (base : BitVec 64) (s : State) (i : Slot) : Region :=
  if i.val = 9 then regionSlice (literals base) 272 32 else regionSlice (stackBuffer s) (32 * i.val) 32

private theorem stack_slot_fits (i : Slot) (regular : i.val ≠ 9) : 32 * i.val + 32 ≤ 288 := by
  have := i.isLt
  omega

private theorem slot_area (base : BitVec 64) (s t : State) (i : Slot)
    (stack : t.sp = (stackBuffer s).base) (coefficientAddress : t.readReg64 .x27 = base + 0x930#64) :
    slotRegion t i = slotArea base s i := by
  have casts : ∀ j : Slot, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * j.val) := by
    decide +kernel
  by_cases h : i.val = 9
  · simp [slotRegion, slotArea, argumentAddress, h, coefficientAddress, literals, regionSlice, BitVec.add_assoc]
  · simp [slotRegion, slotArea, argumentAddress, h, casts i, stack, regionSlice]

private theorem area_valid {base : BitVec 64} {s : State} (c : Invocation base s) (i : Slot) :
    (slotArea base s i).Valid := by
  by_cases h : i.val = 9
  · simp only [slotArea, if_pos h]
    exact regionSlice_valid _ _ _ c.table.valid (by change _ ≤ 304; decide)
  · simp only [slotArea, if_neg h]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by
      change _ ≤ 384
      have := stack_slot_fits i h
      omega)

private theorem area_separate {base : BitVec 64} {s : State} (c : Invocation base s) (i j : Slot)
    (different : i ≠ j) : (slotArea base s i).Disjoint (slotArea base s j) := by
  have diff : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  have insideTable : ∀ p, (regionSlice (literals base) 272 32).Contains p → (literals base).Contains p :=
    regionSlice_inside _ _ _ c.table.valid (by change _ ≤ 304; decide)
  have insideStack (k : Slot) (localSlot : k.val ≠ 9) :
      ∀ p, (regionSlice (stackBuffer s) (32 * k.val) 32).Contains p → (stackBuffer s).Contains p :=
    regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 384; have := stack_slot_fits k localSlot; omega)
  by_cases hi : i.val = 9 <;> by_cases hj : j.val = 9
  · exact (diff (hi.trans hj.symm)).elim
  · simp only [slotArea, if_pos hi, if_neg hj]
    exact disjoint_subsets (fun p overlaps => c.stackTable p ⟨overlaps.2, overlaps.1⟩)
      insideTable (insideStack j hj)
  · simp only [slotArea, if_neg hi, if_pos hj]
    exact disjoint_subsets c.stackTable (insideStack i hi) insideTable
  · simp only [slotArea, if_neg hi, if_neg hj]
    have iFit := stack_slot_fits i hi
    have jFit := stack_slot_fits j hj
    rcases lt_or_gt_of_ne diff with h | h
    · exact regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by omega) (by change _ ≤ 384; omega)
    · intro p overlap
      exact regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid
        (by omega) (by change _ ≤ 384; omega) p ⟨overlap.2, overlap.1⟩

theorem ready_resources {base : BitVec 64} {s : State} {a b : List Crypto.ARM64.Imported.InstructionObservation}
    (c : Invocation base s) (opening : LinkedExecution (imageAt base) s a (openFrame s))
    (opened : Opened (base := base) s (openFrame s))
    (copies : LinkedExecution (imageAt base) (openFrame s) b (runDecoded copyInput (openFrame s)))
    (copied : InputCopied (openFrame s) (runDecoded copyInput (openFrame s))) :
    Resources base (runDecoded copyInput (openFrame s)) := by
  let t := runDecoded copyInput (openFrame s)
  have fromStart := opening.append copies
  have stack : t.sp = (stackBuffer s).base := copied.stack.trans opened.stack
  have coefficientAddress := copied.coefficient.trans opened.coefficient
  have poolAddress : t.readReg64 .x28 = (literals base).base := copied.modulus.trans opened.modulus
  have address := slot_area base s t
  have areas (i : Slot) := address i stack coefficientAddress
  have readonly : ∀ p, (literals base).Contains p → t.mem.cells p = s.mem.cells p :=
    copied_keeps_shared c opened opening _ c.stackTable
  have readStack := retains_readable fromStart _ c.stackRead
  have writeStack := retains_writable fromStart _ c.stackWrite
  have readTable := retains_readable fromStart _ c.table
  have regPool : modulusRegion t = regionSlice (literals base) 0 40 := by
    simp [modulusRegion, poolAddress, regionSlice]
  have regionValid : (modulusRegion t).Valid := by
    rw [regPool]
    exact regionSlice_valid _ _ _ c.table.valid (by change _ ≤ 304; decide)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, regionValid, ?_, ?_, ?_, ?_, ?_, ?_, copied.status.trans opened.status⟩
  · intro i
    rw [areas]
    exact area_valid c i
  · intro i j distinct
    rw [areas, areas]
    exact area_separate c i j distinct
  · intro i
    change ReadBlock t.mem (slotRegion t i).base
    rw [areas, slotArea]
    split
    · exact read_block _ _ readTable 272 (by change 272 + 32 ≤ 304; decide)
    · apply read_block _ _ readStack
      change _ ≤ 384
      have := stack_slot_fits i ‹_›
      omega
  · intro i regular
    change WriteBlock t.mem (slotRegion t i).base
    rw [areas, slotArea, if_neg regular]
    apply write_block _ _ writeStack
    change _ ≤ 384
    have := stack_slot_fits i regular
    omega
  · intro i
    rw [areas, regPool, slotArea]
    split
    · exact fun p overlap =>
        regionSlices_disjoint _ 0 40 272 32 c.table.valid (by decide) (by change 272 + 32 ≤ 304; decide) p ⟨overlap.2, overlap.1⟩
    · apply disjoint_subsets c.stackTable
      · apply regionSlice_inside _ _ _ c.stackWrite.valid
        change _ ≤ 384
        have := stack_slot_fits i ‹_›
        omega
      · exact regionSlice_inside _ _ _ c.table.valid (by change _ ≤ 304; decide)
  · rw [poolAddress]
    have read := read_block _ _ readTable 0 (by change 0 + 32 ≤ 304; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read
  · rw [poolAddress]
    exact caller_region_read _ _ c.table.valid readTable.read 32 8 (by change 32 + 8 ≤ 304; decide)
  · rw [poolAddress]
    have same := read_limbs_on c.table.valid readonly 0 (by change 0 + 32 ≤ 304; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at same
    rw [same]
    exact c.primeWord
  · rw [poolAddress]
    have same := read_word_on c.table.valid readonly 32 (by change 32 + 8 ≤ 304; decide)
    rw [same]
    exact c.inverseWord
  · intro routine
    exact fromStart.keeps_code (c.loaded routine)

end Crypto.Secp256k1.PointDouble.ARM64
