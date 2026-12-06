import Proofs.SHA512Block.ARM64InputWord
import Proofs.SHA512Block.RISCV64ScheduleReference
import Proofs.SHA512Block.Endian

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub canRead_write64 canWrite_write64)
open Crypto.SHA512Block (wellOrderedBytes reverse_read64_be)
open Crypto.SHA512Block.RISCV64 (StoredSchedule wordOffset)
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

structure LoadWordPointers (s out : Arm64.State) : Prop where
  source : out.readReg64 .x1 = s.readReg64 .x1
  destination : out.readReg64 .x4 = s.readReg64 .x4
  hash : out.readReg64 .x0 = s.readReg64 .x0
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  stack : out.sp = s.sp

private theorem countdownBranch (count : BitVec 64) :
    Arm64.ConditionHolds .NE (Arm64.AddWithCarry64 count (~~~1#64) true).2 =
      (count - 1#64 != 0#64) := by
  change (!((Arm64.AddWithCarry64 count (~~~1#64) true).1 == 0#64)) = _
  rw [addWithCarry64_sub]
  rfl

theorem loadWordLatch_effect (s : Arm64.State) :
    let out := runDecoded loadWordLatch s
    out.readReg64 .x15 = s.readReg64 .x15 - 1#64 ∧
      out.pc = s.pc + (if s.readReg64 .x15 = 1#64 then 8#64 else -12#64) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ LoadWordPointers s out := by
  let val := s.readReg64 .x15
  let ps := (Arm64.AddWithCarry64 val (~~~1#64) true).2
  let mid := ((s.writeReg64 .x15 (val - 1#64)).setPState ps).advancePC
  have insn : Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUBS .x15 .x15 1#12 false) s = mid := by
    change ((s.writeReg64 .x15 (Arm64.AddWithCarry64 val (~~~1#64) true).1).setPState ps).advancePC = mid
    rw [addWithCarry64_sub]
  have shape : runDecoded loadWordLatch s = if Arm64.ConditionHolds .NE ps then
      mid.setPC (mid.pc + (-16#64)) else mid.advancePC := by
    unfold loadWordLatch
    simp only [runDecoded, insn]
    rfl
  have cmp : Arm64.ConditionHolds .NE ps = decide (val ≠ 1#64) := by
    rw [show ps = _ from rfl, countdownBranch]
    have bridge (w : BitVec 64) : (w - 1#64 != 0#64) = decide (w ≠ 1#64) := by
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne, BitVec.sub_eq_iff_eq_add]
    exact bridge val
  dsimp only
  rw [shape, cmp]
  by_cases terminal : val = 1#64
  · have equal : s.readReg64 .x15 = 1#64 := terminal
    have done : decide (val ≠ 1#64) = false := decide_eq_false (fun h => h terminal)
    simp only [done, Bool.false_eq_true, if_false, equal, if_true]
    refine ⟨?_, by simp [mid, Arm64.State.advancePC, Arm64.State.setPState,
      Arm64.State.writeReg64, Arm64.RegFile.write, BitVec.add_assoc], rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    change val - 1#64 = _
    rw [terminal]
  · have neq : s.readReg64 .x15 ≠ 1#64 := terminal
    have loop : decide (val ≠ 1#64) = true := decide_eq_true terminal
    simp only [loop, if_true, neq, if_false]
    exact ⟨rfl, by simp [mid, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC,
      Arm64.State.writeReg64, Arm64.RegFile.write, BitVec.add_assoc], rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

def inputWords (s : Arm64.State) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE
    (wellOrderedBytes s.mem (s.readReg64 .x1 + wordOffset i)))

def initialBlock (s : Arm64.State) : Block := Vector.ofFn (fun i => inputWords s i.val)

def loadInputRun (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded loadWordLatch (runDecoded loadWordCode (loadInputRun s n))

structure LoadInputGrant (s : Arm64.State) : Prop where
  count : s.readReg64 .x15 = 16#64
  source : ∀ i : Fin 16, s.mem.canRead (s.readReg64 .x1 + wordOffset i.val) 8 = true
  target : ∀ i : Fin 16, s.mem.canWrite (s.readReg64 .x4 + wordOffset i.val) 8 = true
  separate : ∀ i : Fin 16, ∀ j : Fin 8,
    128 ≤ (s.readReg64 .x1 + wordOffset i.val + BitVec.ofNat 64 j.val - s.readReg64 .x4).toNat

structure LoadInputView (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (s.readReg64 .x4) (inputWords s) n
  source : out.readReg64 .x1 = s.readReg64 .x1 + wordOffset n
  target : out.readReg64 .x4 = s.readReg64 .x4 + wordOffset n
  count : out.readReg64 .x15 = BitVec.ofNat 64 (16 - n)
  pc : out.pc = s.pc + (if n = 16 then 20#64 else 0#64)
  hash : out.readReg64 .x0 = s.readReg64 .x0
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  stack : out.sp = s.sp
  status : out.status = s.status

private theorem inputWord_unmodified (s : Arm64.State) (ready : LoadInputGrant s) (n : Nat) (fit : n < 16) :
    (writeWords s.mem (s.readReg64 .x4) (inputWords s) n).read64 (s.readReg64 .x1 + wordOffset n) =
      s.mem.read64 (s.readReg64 .x1 + wordOffset n) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  exact (show 8 * n ≤ 128 by omega).trans (ready.separate ⟨n, fit⟩ j)

private theorem inputRead_kept (m : Arm64.Memory) (base : BitVec 64) (words : Nat → BitVec 64)
    (n : Nat) (p : BitVec 64) (read : m.canRead p 8 = true) :
    (writeWords m base words n).canRead p 8 = true := by
  induction n with
  | zero => exact read
  | succ n ih => exact canRead_write64 _ _ _ _ _ ih

private theorem inputWrite_kept (m : Arm64.Memory) (base : BitVec 64) (words : Nat → BitVec 64)
    (n : Nat) (p : BitVec 64) (write : m.canWrite p 8 = true) :
    (writeWords m base words n).canWrite p 8 = true := by
  induction n with
  | zero => exact write
  | succ n ih => simpa only [writeWords, canWrite_write64] using ih

private theorem decrement : ∀ n : Fin 16,
    BitVec.ofNat 64 (16 - n.val) - 1#64 = BitVec.ofNat 64 (16 - (n.val + 1)) ∧
      (BitVec.ofNat 64 (16 - n.val) = 1#64 ↔ n.val + 1 = 16) := by decide +kernel

private theorem movePointer (base : BitVec 64) (n : Nat) :
    base + wordOffset n + 8#64 = base + wordOffset (n + 1) := by
  rw [wordOffset, wordOffset, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem loadInputRun_effect (s : Arm64.State) (input : LoadInputGrant s) (n : Nat) (fit : n ≤ 16) :
    LoadInputView s (loadInputRun s n) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, input.count, ?_, rfl, rfl, rfl, rfl⟩ <;> simp [wordOffset, loadInputRun]
  | succ n ih =>
    let mid := loadInputRun s n
    let core := runDecoded loadWordCode mid
    let next := runDecoded loadWordLatch core
    have prev := ih (by omega)
    have rd : mid.mem.canRead (mid.readReg64 .x1) 8 = true := by
      rw [prev.memory, prev.source]
      exact inputRead_kept _ _ _ _ _ (input.source ⟨n, by omega⟩)
    have wr : mid.mem.canWrite (mid.readReg64 .x4) 8 = true := by
      rw [prev.memory, prev.target]
      exact inputWrite_kept _ _ _ _ _ (input.target ⟨n, by omega⟩)
    have effect := loadWord_effect mid rd wr
    have latch := loadWordLatch_effect core
    have value : inputWord mid = inputWords s n := by
      rw [inputWord, prev.memory, prev.source, inputWord_unmodified s input n (by omega), reverse_read64_be]
      rfl
    change LoadInputView s next (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_,
      latch.2.2.2.2.hash.trans (effect.hash.trans prev.hash),
      latch.2.2.2.2.blocks.trans (effect.blocks.trans prev.blocks),
      latch.2.2.2.2.stack.trans (effect.sp.trans prev.stack),
      latch.2.2.2.1.trans (effect.status.trans prev.status)⟩
    · rw [latch.2.2.1, effect.memory, prev.memory, prev.target, value]
      rfl
    · rw [latch.2.2.2.2.source, effect.source, prev.source, movePointer]
    · rw [latch.2.2.2.2.destination, effect.destination, prev.target, movePointer]
    · rw [latch.1, effect.count, prev.count]
      exact (decrement ⟨n, by omega⟩).1
    · rw [latch.2.1, effect.pc, prev.pc, if_neg (by omega), BitVec.add_zero,
        effect.count, prev.count, BitVec.add_assoc]
      simp only [(decrement ⟨n, by omega⟩).2]
      split <;> rfl

theorem loadInputRun_reference (s : Arm64.State) (input : LoadInputGrant s) :
    StoredSchedule (loadInputRun s 16).mem (s.readReg64 .x4) (initialBlock s).toArray := by
  intro i hi
  have fit : i < 16 := by simpa [initialBlock] using hi
  rw [(loadInputRun_effect s input 16 (by decide)).memory, wordOffset,
    writeWords_word _ _ _ 16 i fit (by decide), getElem!_pos (initialBlock s).toArray i hi]
  simp [initialBlock]

end Crypto.SHA512Block.ARM64
