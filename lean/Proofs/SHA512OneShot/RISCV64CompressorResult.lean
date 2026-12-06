import Proofs.SHA512OneShot.RISCV64CompressorSail
import Proofs.SHA512OneShot.RISCV64BlockLoopFrame
import Reference.SHA512Digest

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Memory)
open Crypto.Reference.SHA512Block (Block compress roundConstant)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (execute align_link frameSlotAddress savedOffset savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (address_delta address_reconstruct read8_of_cell)

private theorem afterGate_stack (s : CPU) : (blockAfterGate s).reg 2#5 = localBase s := by
  unfold blockAfterGate
  rw [blockGate_effect, Crypto.RISCV64.reg_advance]
  have enter := (wideEnter_effect s 640).1
  change (blockSaved s).reg 2#5 = localBase s
  unfold CPU.reg
  rw [show (blockSaved s).regs = _ from enter]
  change (s.put 2#5 (localBase s)).reg 2#5 = localBase s
  simp

private theorem afterGate_hash (s : CPU) : (blockAfterGate s).reg 10#5 = s.reg 10#5 := by
  unfold blockAfterGate
  rw [blockGate_effect, Crypto.RISCV64.reg_advance]
  have enter := (wideEnter_effect s 640).1
  change (blockSaved s).reg 10#5 = s.reg 10#5
  unfold CPU.reg
  rw [show (blockSaved s).regs = _ from enter]
  change (s.put 2#5 (localBase s)).reg 10#5 = s.reg 10#5
  simp (config := {decide := true})

private theorem afterGate_memory (s : CPU) : (blockAfterGate s).mem = (blockSaved s).mem := by
  unfold blockAfterGate
  rw [blockGate_effect]
  rfl

set_option maxRecDepth 8192 in
theorem runCompressor_stack (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopOperands (blockAfterGate s) blocks) :
    (runCompressor blocks.length s).reg 2#5 = s.reg 2#5 := by
  have finished := runBlocks_progress _ _ (deriveLoopInputs _ _ ready fit) fit ready.count
  have sp : (compressorEnd blocks.length s).reg 2#5 = localBase s :=
    finished.stack.trans (afterGate_stack s)
  unfold runCompressor
  rw [(wideLeave_effect (compressorEnd blocks.length s) 640).1, sp]
  exact BitVec.sub_add_cancel _ _

private theorem hashWord (s : CPU) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (s.reg 10#5 + wordOffset i.val) := by
  fin_cases i <;> simp [inputHash, Crypto.Reference.SHA512Block.State.words, wordOffset] <;> rfl

set_option maxRecDepth 8192 in
theorem runCompressor_digest (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopOperands (blockAfterGate s) blocks) (i : Fin 8) :
    (runCompressor blocks.length s).mem.read64 (s.reg 10#5 + wordOffset i.val) =
      (blocks.foldl (fun state block => compress block state) (inputHash (blockAfterGate s))).words.get i := by
  have loops := deriveLoopInputs _ _ ready fit
  have hash := runBlocks_hash blocks (blockAfterGate s) loops fit ready.count
  have kept := runBlocks_progress _ _ loops fit ready.count
  have ctx : (compressorEnd blocks.length s).reg 10#5 = s.reg 10#5 :=
    kept.context.trans (afterGate_hash s)
  unfold runCompressor
  rw [(wideLeave_effect (compressorEnd blocks.length s) 640).2.2.1, ← ctx]
  rw [← hashWord]
  exact congrArg (fun state => state.words.get i) hash

private theorem savedOutside (s : CPU) (p : Addr) (frame : outsideFrame s p) :
    (blockSaved s).mem.cells p = s.mem.cells p := by
  have away : 8 * 13 ≤ (p - savedBase s).toNat := by
    by_contra! close
    let delta := (p - savedBase s).toNat
    have reconstructed : savedBase s + BitVec.ofNat 64 delta = p :=
      address_reconstruct (savedBase s) p
    rw [← local_saved_base, BitVec.add_assoc,
      show 640#64 + BitVec.ofNat 64 delta = BitVec.ofNat 64 (640 + delta) from
        (BitVec.ofNat_add 640 delta).symm] at reconstructed
    change 752 ≤ (p - localBase s).toNat at frame
    change delta < 8 * 13 at close
    rw [← reconstructed, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at frame
    omega
  rw [show (blockSaved s).mem = _ from (wideEnter_effect s 640).2]
  exact writeWords_outside _ _ _ _ _ away

set_option maxRecDepth 8192 in
theorem runCompressor_outside (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopOperands (blockAfterGate s) blocks)
    (p : Addr) (frame : outsideFrame s p) (digest : 64 ≤ (p - s.reg 10#5).toNat) :
    (runCompressor blocks.length s).mem.cells p = s.mem.cells p := by
  have finished := runBlocks_progress _ _ (deriveLoopInputs _ _ ready fit) fit ready.count
  have outside := finished.outside p (by rw [afterGate_stack]; exact (by decide : 640 ≤ 752).trans frame)
    (by rwa [afterGate_hash])
  have observed : (compressorEnd blocks.length s).mem.cells p = (blockSaved s).mem.cells p := by
    rw [show (compressorEnd blocks.length s).mem.cells p = _ from outside, afterGate_memory]
  have returnMemory : (runCompressor blocks.length s).mem = (compressorEnd blocks.length s).mem :=
    (wideLeave_effect _ 640).2.2.1
  rw [returnMemory, observed, savedOutside s p frame]

set_option maxRecDepth 8192 in
theorem frameSlot_survives (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopOperands (blockAfterGate s) blocks)
    (hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i))
    (i : Fin 13) :
    (compressorEnd blocks.length s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  have finished := runBlocks_progress _ _ (deriveLoopInputs _ _ ready fit) fit ready.count
  have saved : (compressorEnd blocks.length s).mem.read64
      (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (blockAfterGate s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have position : (p - localBase s).toNat = 640 + 8 * i.val + j.val := by
      have fit := i.isLt
      have octet := j.isLt
      unfold p
      rw [← local_saved_base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add, address_delta,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    apply finished.outside
    · change 640 ≤ (p - (blockAfterGate s).reg 2#5).toNat
      rw [afterGate_stack, position]
      omega
    · change 64 ≤ (p - (blockAfterGate s).reg 10#5).toNat
      rw [afterGate_hash]
      by_contra! clash
      let d := (p - s.reg 10#5).toNat
      have reconstruction := address_reconstruct (s.reg 10#5) p
      have away := hashDisjoint d clash
      change 752 ≤ (s.reg 10#5 + BitVec.ofNat 64 d - localBase s).toNat at away
      rw [reconstruction, position] at away
      have := i.isLt
      have := j.isLt
      omega
  rw [saved, afterGate_memory, show (blockSaved s).mem = _ from (wideEnter_effect s 640).2]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

set_option maxRecDepth 8192 in
theorem runCompressor_returns (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopOperands (blockAfterGate s) blocks)
    (hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i))
    (returnEven : (s.reg 1#5).toNat % 2 = 0) :
    (runCompressor blocks.length s).pc = s.reg 1#5 := by
  have finished := runBlocks_progress _ _ (deriveLoopInputs _ _ ready fit) fit ready.count
  have sp : (compressorEnd blocks.length s).reg 2#5 = localBase s :=
    finished.stack.trans (afterGate_stack s)
  have saved := frameSlot_survives s blocks fit ready hashDisjoint 0
  have ra : (compressorEnd blocks.length s).mem.read64 (savedBase s) = s.reg 1#5 := by simpa using saved
  unfold runCompressor
  rw [(wideLeave_effect (compressorEnd blocks.length s) 640).2.1, sp,
    show BitVec.ofNat 64 640 = 640#64 from rfl, local_saved_base, ra, align_link _ returnEven]

set_option maxRecDepth 8192 in
theorem runCompressor_saved (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopOperands (blockAfterGate s) blocks)
    (hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i))
    (i : Fin 13) :
    (runCompressor blocks.length s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  have present : frameSlot i.val ∈ frameSlots := by
    have complete : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    rw [complete]
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  have finished := runBlocks_progress _ _ (deriveLoopInputs _ _ ready fit) fit ready.count
  have sp : (compressorEnd blocks.length s).reg 2#5 = localBase s :=
    finished.stack.trans (afterGate_stack s)
  unfold runCompressor
  rw [(wideLeave_effect (compressorEnd blocks.length s) 640).2.2.2 _ present,
    frameSlotAddress, savedOffset, frameSlot_index i, sp,
    BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 640 = 640#64 from rfl, local_saved_base]
  exact frameSlot_survives s blocks fit ready hashDisjoint i

private theorem afterGate_register (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (blockAfterGate s).reg r = s.reg r := by
  unfold blockAfterGate
  rw [blockGate_effect, Crypto.RISCV64.reg_advance]
  unfold CPU.reg
  rw [show (blockSaved s).regs = _ from (wideEnter_effect s 640).1]
  change (s.put 2#5 (localBase s)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem afterGate_readWord (s : CPU) (p : Addr)
    (outside : ∀ i : Fin 8, outsideFrame s (p + BitVec.ofNat 64 i.val)) :
    (blockAfterGate s).mem.read64 p = s.mem.read64 p := by
  rw [afterGate_memory]
  exact read64_eq_of_cells _ (fun j => savedOutside _ _ (outside j))

private theorem inputBytes_congr (m t : Memory) (p : Addr) (n : Nat)
    (same : ∀ i < n, m.read8 (p + BitVec.ofNat 64 i) = t.read8 (p + BitVec.ofNat 64 i)) :
    inputBytes m p n = inputBytes t p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : m.read8 p = t.read8 p := by simpa using same 0 (by omega)
    have tail (i : Nat) (fit : i < n) :
        m.read8 (p + 1#64 + BitVec.ofNat 64 i) = t.read8 (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add]
      exact same _ (by omega)
    simp only [inputBytes, first, ih _ tail]

structure CompressorInput (s : CPU) (blocks : List Block) : Prop where
  fit : blocks.length < 2 ^ 64
  nonempty : blocks ≠ []
  count : s.reg 12#5 = BitVec.ofNat 64 blocks.length
  hashDisjoint : ∀ j < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 j)
  tableDisjoint : ∀ j < 640, outsideFrame s (s.pc + 0x600#64 + BitVec.ofNat 64 j)
  tableHashApart : ∀ j < 640, 64 ≤ (s.pc + 0x600#64 + BitVec.ofNat 64 j - s.reg 10#5).toNat
  constants : ∀ i : Fin 80, s.mem.read64 (s.pc + 0x600#64 + wordOffset i.val) = roundConstant i
  blockDisjoint : ∀ i : Fin blocks.length, ∀ j < 128,
    outsideFrame s (sourceAt s i.val + BitVec.ofNat 64 j)
  blockHashApart : ∀ i : Fin blocks.length, ∀ j < 128,
    64 ≤ (sourceAt s i.val + BitVec.ofNat 64 j - s.reg 10#5).toNat
  words : ∀ i : Fin blocks.length, ∀ j : Fin 16,
    messageWord s.mem (sourceAt s i.val) j.val = (blocks.get i).get j
  returnEven : (s.reg 1#5).toNat % 2 = 0

private theorem constantsAfterGate (s : CPU) (blocks : List Block) (ready : CompressorInput s blocks) :
    constantsAt (blockAfterGate s) = s.pc + 0x600#64 := by
  have nonzero : s.reg 12#5 ≠ 0#64 := by
    rw [ready.count]
    intro h
    have value := congrArg BitVec.toNat h
    change blocks.length % 2 ^ 64 = 0 at value
    rw [Nat.mod_eq_of_lt ready.fit] at value
    exact ready.nonempty (List.length_eq_zero_iff.mp value)
  have savedNonzero : (blockSaved s).reg 12#5 ≠ 0#64 := by
    have same : (blockSaved s).reg 12#5 = (blockAfterGate s).reg 12#5 := by
      unfold blockAfterGate
      rw [blockGate_effect, Crypto.RISCV64.reg_advance]
    rwa [same, afterGate_register _ _ (by decide)]
  unfold constantsAt blockAfterGate
  rw [blockGate_effect, if_neg savedNonzero, Crypto.RISCV64.pc_advance, show (blockSaved s).pc = _ from wideCompressorFrame_pc s,
    BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem compressorOperands (s : CPU) (blocks : List Block) (ready : CompressorInput s blocks) :
    LoopOperands (blockAfterGate s) blocks := by
  have source (i : Nat) : sourceAt (blockAfterGate s) i = sourceAt s i := by
    unfold sourceAt
    rw [afterGate_register _ _ (by decide)]
  have table := constantsAfterGate s blocks ready
  refine ⟨(afterGate_register _ _ (by decide)).trans ready.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j bound
    rw [afterGate_hash, afterGate_stack]
    exact (by decide : 640 ≤ 752).trans (ready.hashDisjoint j bound)
  · intro j bound
    rw [table, afterGate_stack]
    exact (by decide : 640 ≤ 752).trans (ready.tableDisjoint j bound)
  · intro j bound
    rw [table, afterGate_hash]
    exact ready.tableHashApart j bound
  · intro i
    rw [table, ← ready.constants i]
    apply afterGate_readWord
    intro j
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact ready.tableDisjoint _ (by have := i.isLt; have := j.isLt; omega)
  · intro i j bound
    rw [source, afterGate_stack]
    exact (by decide : 640 ≤ 752).trans (ready.blockDisjoint i j bound)
  · intro i j bound
    rw [source, afterGate_hash]
    exact ready.blockHashApart i j bound
  · intro i j
    rw [source, ← ready.words i j, messageWord, messageWord]
    congr 2
    apply inputBytes_congr
    intro k bound
    apply read8_of_cell
    rw [afterGate_memory, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact savedOutside _ _ (ready.blockDisjoint i _ (by have := j.isLt; omega))

private theorem initialHash_stable (s : CPU) (blocks : List Block) (ready : CompressorInput s blocks) :
    inputHash (blockAfterGate s) = inputHash s := by
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i hi
  change (inputHash (blockAfterGate s)).words.get ⟨i, hi⟩ = (inputHash s).words.get ⟨i, hi⟩
  rw [hashWord, hashWord, afterGate_hash]
  apply afterGate_readWord
  intro j
  rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
  exact ready.hashDisjoint _ (by have := j.isLt; omega)

set_option maxRecDepth 8192 in
theorem runCompressor_reference (s : CPU) (blocks : List Block) (ready : CompressorInput s blocks) (i : Fin 8) :
    (runCompressor blocks.length s).mem.read64 (s.reg 10#5 + wordOffset i.val) =
      (blocks.foldl (fun state block => compress block state) (inputHash s)).words.get i := by
  have digest := runCompressor_digest s blocks ready.fit (compressorOperands s blocks ready) i
  rwa [initialHash_stable s blocks ready] at digest

attribute [local irreducible] runCompressor

set_option maxRecDepth 8192 in
theorem runCompressor_one (s : CPU) (block : Block) (ready : CompressorInput s [block]) :
    OneBlockResult s (runCompressor [block].length s) block := by
  have operands := compressorOperands s [block] ready
  refine ⟨?_, runCompressor_stack s [block] ready.fit operands,
    runCompressor_returns s [block] ready.fit operands ready.hashDisjoint ready.returnEven,
    runCompressor_saved s [block] ready.fit operands ready.hashDisjoint, ?_⟩
  · intro i
    exact runCompressor_reference s [block] ready i
  · intro p frame digest
    exact runCompressor_outside s [block] ready.fit operands p frame digest

end Crypto.SHA512OneShot.RISCV64
