import Proofs.BlsFp2MulFpStandard.RISCVStages

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFpMul (referenceValue negInverse)
open Crypto.BlsFpMul.RISCV64 (writeLimbs readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (stagedCode SerialResult serial_effect Inputs
  poolAddress Footprints leftRegion rightRegion resultRegion constantRegion restore_saved)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedMemory savedStack saveRegs read_outside_stack save_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

set_option maxRecDepth 10000

def fullCode := stagedCode.map Crypto.AES128CTR.RISCV64.Op.core
def frameMemory (s : CPU) := writeWords s.mem (frameBase s) (frameWord s) 4

theorem outer_stack_valid {base : Addr} (c : Resources base) : (stack c.cpu).Valid := by
  have fact := regionSlice_valid (totalStack c.cpu) 80 32 c.stackReadable.extent (by change 80 + 32 ≤ 112; decide)
  change (⟨(totalStack c.cpu).base + 80#64, 32⟩ : Region).Valid at fact
  rw [← show (stack c.cpu).base = (totalStack c.cpu).base + 80#64 by
    simpa using ownStack c.cpu 0] at fact
  exact fact

theorem outer_stack_in {base : Addr} (c : Resources base) {p : Addr}
    (hit : (stack c.cpu).Contains p) : (totalStack c.cpu).Contains p := by
  apply regionSlice_inside (totalStack c.cpu) 80 32 c.stackReadable.extent (by change 80 + 32 ≤ 112; decide)
  change (⟨(totalStack c.cpu).base + 80#64, 32⟩ : Region).Contains p
  rw [← show (stack c.cpu).base = (totalStack c.cpu).base + 80#64 by
    simpa using ownStack c.cpu 0]
  exact hit

structure Ready (s : CPU) (hi : Bool) (t : CPU) : Prop where
  pc : t.pc = childBase s.pc
  link : t.reg 1#5 = resume s.pc hi
  sp : t.reg 2#5 = (stack s).base
  a : t.reg 10#5 = (lane (left s) hi).base
  b : t.reg 11#5 = (right s).base
  out : t.reg 12#5 = (lane (destination s) hi).base
  savedA : t.reg 9#5 = (left s).base
  savedB : t.reg 18#5 = (right s).base
  savedOut : t.reg 19#5 = (destination s).base
  before : ∀ p, ¬(totalStack s).Contains p → ¬(destination s).Contains p → t.mem.cells p = s.mem.cells p

def lowEntry (s : CPU) := invoked s.pc false (entered s)
def lowDone (s : CPU) := runDecoded fullCode (lowEntry s)
def middle (s : CPU) := runDecoded prepareUpper (lowDone s)
def highEntry (s : CPU) := invoked s.pc true (middle s)
def highDone (s : CPU) := runDecoded fullCode (highEntry s)
def native (s : CPU) := returned (highDone s)

theorem entry_pc (s : CPU) : (entered s).pc = s.pc + BitVec.ofNat 64 (callOffset false) := rfl

theorem lower_ready {base : Addr} (c : Resources base) : Ready c.cpu false (lowEntry c.cpu) := by
  let s := c.cpu
  change Ready s false (lowEntry s)
  refine ⟨rfl, branch_link _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    first | (
    rw [lowEntry, branch_preserves_reg _ _ _ _ (by decide)] <;>
    simp (config := {decide := true}) [entered, lane, offset, Crypto.HMACSHA256.regionSlice,
      stack, left, right, destination, reg_put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put])

  intro p apart _
  change (frameMemory s).cells p = s.mem.cells p
  have far : ¬(stack s).Contains p := fun hit => apart (outer_stack_in c hit)
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (outer_stack_valid c) p far)


structure ScalarResult (s : CPU) (hi : Bool) (start t : CPU) : Prop where
  before : ∀ p, ¬(totalStack s).Contains p → ¬(destination s).Contains p → t.mem.cells p = s.mem.cells p
  frame : ∀ p, ¬(stackRegion start).Contains p → ¬(resultRegion start).Contains p →
    t.mem.cells p = start.mem.cells p
  value : (readLimbs t.mem (lane (destination s) hi).base).value =
    referenceValue (readLimbs s.mem (lane (left s) hi).base).value (readLimbs s.mem (right s).base).value
  preserved : ∀ r ∈ [3,4,8,9,18,19,20,21,22,23,24,25,26,27], t.reg r = start.reg r
  pc : t.pc = resume s.pc hi
  sp : t.reg 2#5 = (stack s).base
  savedA : t.reg 9#5 = (left s).base
  savedB : t.reg 18#5 = (right s).base
  savedOut : t.reg 19#5 = (destination s).base
  zero : t.reg 10#5 = 0#64

theorem resume_even {base : Addr} (c : Resources base) (hi : Bool) : (resume c.cpu.pc hi).toNat % 2 = 0 := by
  have even := c.placed.even .caller
  change c.cpu.pc.toNat % 2 = 0 at even
  cases hi <;> simp only [resume, callOffset, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.false_eq_true,
    ↓reduceIte, reduceCtorEq] <;> omega

private theorem read_word_agrees (m n : Crypto.RISCV64.Memory) (r : Region) (v : r.Valid)
    (agree : ∀ p, r.Contains p → m.cells p = n.cells p) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  apply agree
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ v _ (by have := j.isLt; omega)

theorem read_limbs_agrees (m n : Crypto.RISCV64.Memory) (r : Region) (v : r.Valid)
    (agree : ∀ p, r.Contains p → m.cells p = n.cells p) (fits : 48 ≤ r.bytes) :
    readLimbs m r.base = readLimbs n r.base := by
  have word (off : Nat) (h : off + 8 ≤ 48) := read_word_agrees m n r v agree off (by omega)
  have w0 := word 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  simp only [readLimbs, w0, show m.read64 (r.base + 8#64) = _ from word 8 (by decide),
    show m.read64 (r.base + 16#64) = _ from word 16 (by decide),
    show m.read64 (r.base + 24#64) = _ from word 24 (by decide),
    show m.read64 (r.base + 32#64) = _ from word 32 (by decide),
    show m.read64 (r.base + 40#64) = _ from word 40 (by decide)]

theorem child_stack_eq {s t : CPU} {hi : Bool} (r : Ready s hi t) :
    stackRegion t = Crypto.HMACSHA256.regionSlice (totalStack s) 0 80 := by
  simp [stackRegion, savedStack, r.sp, stack, frameBase, totalStack, Crypto.HMACSHA256.regionSlice,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem child_stack_in {base : Addr} (c : Resources base) {hi : Bool} {t : CPU} (r : Ready c.cpu hi t)
    {p : Addr} (hit : (stackRegion t).Contains p) : (totalStack c.cpu).Contains p := by
  rw [child_stack_eq r] at hit
  exact regionSlice_inside _ _ _ c.stackReadable.extent (by change 0 + 80 ≤ 112; decide) p hit

theorem child_results {base : Addr} (c : Resources base) {hi : Bool} {t : CPU} (r : Ready c.cpu hi t) :
    resultRegion t = lane (destination c.cpu) hi := by
  simp [resultRegion, r.out, lane, Crypto.HMACSHA256.regionSlice]

theorem child_output_in {base : Addr} (c : Resources base) {hi : Bool} {t : CPU} (r : Ready c.cpu hi t)
    {p : Addr} (hit : (resultRegion t).Contains p) : (destination c.cpu).Contains p := by
  rw [child_results c r] at hit
  exact lane_inside rfl c.outExtent hi hit

private theorem footprints {base : Addr} (c : Resources base) {hi : Bool} {t : CPU}
    (r : Ready c.cpu hi t) : Footprints t := by
  have left : leftRegion t = lane (left c.cpu) hi := by
    simp [leftRegion, r.a, lane, Crypto.HMACSHA256.regionSlice]
  have right : rightRegion t = right c.cpu := by
    simp [rightRegion, r.b, RISCV64.right]
  have pool : constantRegion t = constants c.cpu := by
    simp [constantRegion, poolAddress, constants, r.pc]
  have leftIn : ∀ p, (leftRegion t).Contains p → (RISCV64.left c.cpu).Contains p := by
    intro p hp
    rw [left] at hp
    exact lane_inside rfl c.leftReadable.extent hi hp
  have rightIn : ∀ p, (rightRegion t).Contains p → (RISCV64.right c.cpu).Contains p :=
    fun p hp => right ▸ hp
  have poolIn : ∀ p, (constantRegion t).Contains p → (constants c.cpu).Contains p :=
    fun p hp => pool ▸ hp
  have resultIn : ∀ p, (resultRegion t).Contains p → (destination c.cpu).Contains p :=
    fun p hp => child_output_in c r hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [child_stack_eq r]
    exact regionSlice_valid _ _ _ c.stackReadable.extent (by change 0 + 80 ≤ 112; decide)
  · rw [child_results c r]
    exact lane_valid rfl c.outExtent hi
  · rw [left]
    exact lane_valid rfl c.leftReadable.extent hi
  · exact right.symm ▸ c.rightReadable.extent
  · exact pool.symm ▸ c.tableReadable.extent
  · exact fun p h => c.stackSepOut p ⟨child_stack_in c r h.1, resultIn p h.2⟩
  · exact fun p h => c.stackSepLeft p ⟨child_stack_in c r h.1, leftIn p h.2⟩
  · exact fun p h => c.stackSepRight p ⟨child_stack_in c r h.1, rightIn p h.2⟩
  · exact fun p h => c.stackSepTable p ⟨child_stack_in c r h.1, poolIn p h.2⟩
  · exact fun p h => c.outSepLeft p ⟨resultIn p h.1, leftIn p h.2⟩
  · exact fun p h => c.outSepRight p ⟨resultIn p h.1, rightIn p h.2⟩

private theorem original_words {base : Addr} (c : Resources base) {hi : Bool} {t : CPU}
    (r : Ready c.cpu hi t) (target : Region) (valid : target.Valid) (fits : 48 ≤ target.bytes)
    (stackSep : (totalStack c.cpu).Disjoint target) (outSep : (destination c.cpu).Disjoint target) :
    readLimbs (savedMemory t) target.base = readLimbs c.cpu.mem target.base := by
  rw [Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside t (footprints c r).stack target valid
    (fun p h => stackSep p ⟨child_stack_in c r h.1, h.2⟩) fits]
  exact read_limbs_agrees _ _ _ valid (fun p h => r.before p
    (fun hit => stackSep p ⟨hit, h⟩) (fun hit => outSep p ⟨hit, h⟩)) fits

private theorem original_inverse {base : Addr} (c : Resources base) {hi : Bool} {t : CPU}
    (r : Ready c.cpu hi t) :
    (savedMemory t).read64 (poolAddress t + 48#64) = BitVec.ofNat 64 negInverse := by
  have table : poolAddress t = (constants c.cpu).base := by simp [poolAddress, constants, r.pc]
  rw [table]
  have separate : (stackRegion t).Disjoint (constants c.cpu) :=
    fun p h => c.stackSepTable p ⟨child_stack_in c r h.1, h.2⟩
  rw [read_outside_stack t (footprints c r).stack (constants c.cpu) c.tableReadable.extent separate 48
    (by change 48 + 8 ≤ 56; decide)]
  exact (read_word_agrees _ _ _ c.tableReadable.extent (fun p h => r.before p
    (fun hit => c.stackSepTable p ⟨hit, h⟩) (fun hit => c.outSepTable p ⟨hit, h⟩)) 48
    (by change 48 + 8 ≤ 56; decide)).trans c.inverseMatches

theorem scalar_result {base : Addr} (c : Resources base) {hi : Bool} {t : CPU}
    (r : Ready c.cpu hi t) : ScalarResult c.cpu hi t (runDecoded fullCode t) := by
  let out := runDecoded fullCode t
  have a : readLimbs (savedMemory t) (t.reg 10#5) =
      readLimbs c.cpu.mem (lane (left c.cpu) hi).base := by
    rw [r.a]
    exact original_words c r _ (lane_valid rfl c.leftReadable.extent hi) (by change 48 ≤ 48; decide)
      (fun p h => c.stackSepLeft p ⟨h.1, lane_inside rfl c.leftReadable.extent hi h.2⟩)
      (fun p h => c.outSepLeft p ⟨h.1, lane_inside rfl c.leftReadable.extent hi h.2⟩)
  have b : readLimbs (savedMemory t) (t.reg 11#5) = readLimbs c.cpu.mem (right c.cpu).base := by
    rw [r.b]
    exact original_words c r _ c.rightReadable.extent (by change 48 ≤ 48; decide) c.stackSepRight c.outSepRight
  have pool : readLimbs (savedMemory t) (poolAddress t) = modulusWords := by
    rw [show poolAddress t = (constants c.cpu).base by simp [poolAddress, constants, r.pc]]
    exact (original_words c r _ c.tableReadable.extent (by change 48 ≤ 56; decide) c.stackSepTable c.outSepTable).trans c.poolMatches
  have inputs : Inputs t := ⟨pool, original_inverse c r, by rw [show readLimbs (savedMemory t) (t.reg 11) = _ from b]; exact c.rightCanonical⟩
  obtain ⟨answer, result⟩ := serial_effect t inputs
  have oracle : SerialResult t out answer := result
  have f (p : Addr) (stack : ¬(stackRegion t).Contains p) (dst : ¬(resultRegion t).Contains p) :
      out.mem.cells p = t.mem.cells p := by
    rw [oracle.memory, writeLimbs]
    exact (writeWords_outside _ _ _ _ _
      (caller_outside_delta _ (footprints c r).result p dst)).trans
      (save_outside t (footprints c r).stack p stack)
  have preserved (reg : Reg) (member : reg ∈ [3,4,8,9,18,19,20,21,22,23,24,25,26,27]) :
      out.reg reg = t.reg reg := by
    have split : reg ∈ [3,4,25,26,27] ∨ reg ∈ saveRegs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg <;> decide
    rcases split with stable | saved
    · apply Crypto.AES128CTR.RISCV64.run_keeps_register
      have checked : ∀ reg ∈ ([3,4,25,26,27] : List Reg), fullCode.all
          (fun op => !(op.registerTarget == some reg)) = true := by decide +kernel
      intro op hit h
      have bad := List.all_eq_true.mp (checked reg stable) op hit
      simp [h] at bad
    · obtain ⟨slot, hs, hr⟩ : ∃ slot ∈ saveRegs.zipIdx, slot.1 = reg := by
        have list : saveRegs.zipIdx.map Prod.fst = saveRegs := by decide +kernel
        rw [← list] at saved
        exact List.mem_map.mp saved
      rw [← hr]
      exact restore_saved t out answer (footprints c r) oracle slot hs
  refine ⟨?_, f, ?_, preserved, ?_, oracle.stack.trans r.sp, ?_, ?_, ?_, oracle.status⟩
  · intro p offStack offOut
    exact (f p (fun h => offStack (child_stack_in c r h))
      (fun h => offOut (child_output_in c r h))).trans (r.before p offStack offOut)
  · have value := oracle.refer
    rw [show readLimbs (savedMemory t) (t.reg 10) = _ from a,
      show readLimbs (savedMemory t) (t.reg 11) = _ from b] at value
    rw [← r.out, oracle.memory, writeLimbs]
    change (readLimbs (writeWords (savedMemory t) (t.reg 12#5) (nthWord answer) 6) (t.reg 12#5)).value = _
    have word (i : Nat) (ok : i < 6) := writeWords_word (savedMemory t) (t.reg 12#5)
      (nthWord answer) 6 i ok (by decide)
    have w0 := word 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    have exactWords : readLimbs (writeWords (savedMemory t) (t.reg 12#5) (nthWord answer) 6)
        (t.reg 12#5) = answer := by
      simp only [readLimbs, w0, word 1 (by decide), word 2 (by decide), word 3 (by decide),
        word 4 (by decide), word 5 (by decide)]
      cases answer
      rfl
    rw [exactWords]
    exact value
  · rw [oracle.pc, show t.reg 1 = _ from r.link]
    exact aligned_link _ (resume_even c hi)
  · exact (preserved 9 (by decide)).trans r.savedA
  · exact (preserved 18 (by decide)).trans r.savedB
  · exact (preserved 19 (by decide)).trans r.savedOut

end Crypto.BlsFp2MulFpStandard.RISCV64
