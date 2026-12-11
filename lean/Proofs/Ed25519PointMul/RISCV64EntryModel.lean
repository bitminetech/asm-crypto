import Proofs.Ed25519PointMul.RISCV64Scope
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PointEncode (PointBytes)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (SnapshotDisjoint PointSnapshot snapshot_effect snapshotBase snapshotWord snapshotCode)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells writeWords_byte read64_byte)
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def neutralCode := neutralGroup 0#64 0 ++ neutralGroup 1#64 32 ++
  neutralGroup 1#64 64 ++ neutralGroup 0#64 96

def pointMulPointers : List Op := [scalar (.add 8 0 12) 2, scalar (.add 9 0 10) 2]
def pointMulBaseSnapshot : List Op := snapshotCode 11#5 256 16
def scalarIndexCode : List Op := [scalar (.addi 18 0 255#64) 4]
def pointMulEntry (s : CPU) := execute entryCode s

theorem entryCode_shape : entryCode = callerEnter 384 ++ pointMulPointers ++ pointMulBaseSnapshot ++
    neutralCode ++ scalarIndexCode := by decide +kernel

def neutralWord (i : Nat) : Addr := if i = 4 ∨ i = 8 then 1#64 else 0#64

structure NeutralView (s out : CPU) : Prop where
  mem : out.mem = writeWords s.mem (s.reg 2#5) neutralWord 16
  stack : out.reg 2#5 = s.reg 2#5
  destination : out.reg 8#5 = s.reg 8#5
  scalar : out.reg 9#5 = s.reg 9#5
  pc : out.pc = s.pc + 40#64

private theorem neutralGroup_effect (s : CPU) (first : Addr) (off : Nat) :
    let out := execute (neutralGroup first off) s
    out.mem = writeWords s.mem (s.reg 2#5 + BitVec.ofNat 64 off)
      (fun i => if i = 0 then first else 0#64) 4 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [neutralGroup, writeWords, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, CPU.advance,
    CPU.put, CPU.write, CPU.reg, BitVec.ofNat_add, BitVec.add_assoc]

private def fillNeutral (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute (neutralGroup (neutralWord (4 * n)) (32 * n)) (fillNeutral s n)

private theorem neutral_expand (m : Arm64.Memory) (base : Addr) (n : Nat) :
    writeWords (writeWords m base neutralWord (4 * n)) (base + BitVec.ofNat 64 (32 * n))
      (fun i => if i = 0 then neutralWord (4 * n) else 0#64) 4 =
        writeWords m base neutralWord (4 * (n + 1)) := by
  have off : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by omega
  have x1 : neutralWord (4 * n + 1) = 0#64 := by simp [neutralWord]; omega
  have x2 : neutralWord (4 * n + 1 + 1) = 0#64 := by simp [neutralWord]; omega
  have x3 : neutralWord (4 * n + 1 + 1 + 1) = 0#64 := by simp [neutralWord]; omega
  have address (k : Nat) :
      base + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 (8 * k) =
        base + BitVec.ofNat 64 (8 * (4 * n + k)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, ← Nat.mul_assoc]
  rw [off]
  simp only [writeWords, if_neg (by decide : ¬ 1 = 0), if_neg (by decide : ¬ 2 = 0),
    if_neg (by decide : ¬ 3 = 0), x1, x2, x3]
  have a0 : base + BitVec.ofNat 64 (32 * n) = base + BitVec.ofNat 64 (8 * (4 * n)) := by
    rw [← Nat.mul_assoc]
  have a1 := address 1
  have a2 := address 2
  have a3 := address 3
  rw [BitVec.add_zero, a3, a2, a1, a0]
  rfl

private theorem neutralPrefix (s : CPU) (n : Nat) :
    let out := fillNeutral s n
    out.mem = writeWords s.mem (s.reg 2#5) neutralWord (4 * n) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.pc = s.pc + BitVec.ofNat 64 (10 * n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, by simp [fillNeutral]⟩
  | succ n ih =>
    let before := fillNeutral s n
    have group := neutralGroup_effect before (neutralWord (4 * n)) (32 * n)
    change (execute (neutralGroup (neutralWord (4 * n)) (32 * n)) before).mem = _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, group.2.1.trans ih.2.1, group.2.2.1.trans ih.2.2.1, group.2.2.2.1.trans ih.2.2.2.1, ?_⟩
    · rw [group.1, show before.mem = _ from ih.1, show before.reg 2#5 = _ from ih.2.1, neutral_expand]
    · change (execute (neutralGroup (neutralWord (4 * n)) (32 * n)) before).pc = _
      rw [group.2.2.2.2, show before.pc = _ from ih.2.2.2.2, Nat.mul_succ,
        BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem neutralCode_effect (s : CPU) : NeutralView s (execute neutralCode s) := by
  have equal : execute neutralCode s = fillNeutral s 4 := by
    simp only [neutralCode, execute_append]
    rfl
  rw [equal]
  have view := neutralPrefix s 4
  exact ⟨view.1, view.2.1, view.2.2.1, view.2.2.2.1, view.2.2.2.2⟩


def neutralBytes : PointBytes := Vector.ofFn fun i => if i.val = 32 ∨ i.val = 64 then 1 else 0

theorem pointAt_agrees (s t : CPU) (p : Addr) (same : ∀ j : Fin 128,
    t.mem.cells (p + BitVec.ofNat 64 j.val) = s.mem.cells (p + BitVec.ofNat 64 j.val)) :
    pointAt t p = pointAt s p := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (same ⟨j, hj⟩))

private theorem byteOffset (p : Addr) (i : Nat) :
    p + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) = p + BitVec.ofNat 64 i := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]

theorem neutralCode_reference (s : CPU) :
    pointAt (execute neutralCode s) (s.reg 2#5) = neutralBytes := by
  apply Vector.ext
  intro j hj
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have word := writeWords_byte s.mem (s.reg 2#5) neutralWord 16 (j / 8) k (by omega) (by decide)
  rw [show k.val = j % 8 from rfl, byteOffset] at word
  simp only [pointAt, Vector.getElem_ofFn, (neutralCode_effect s).mem, word, neutralBytes]
  exact (show ∀ i : Fin 128, UInt8.ofBitVec ((neutralWord (i.val / 8)).extractLsb' (8 * (i.val % 8)) 8) =
    (if i.val = 32 ∨ i.val = 64 then 1 else 0) by decide +kernel) ⟨j, hj⟩

theorem snapshot_reference (s : CPU) (source : Reg) (temp : source ≠ 5#5) (off : Nat)
    (away : SnapshotDisjoint s source off) :
    pointAt (execute (snapshotCode source off 16) s) (snapshotBase s off) = pointAt s (s.reg source) := by
  have copy := snapshot_effect s source temp off 16 (by decide) away
  apply Vector.ext
  intro j hj
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have word := writeWords_byte s.mem (snapshotBase s off) (snapshotWord s source) 16
    (j / 8) k (by omega) (by decide)
  rw [snapshotWord, read64_byte, show k.val = j % 8 from rfl, byteOffset, byteOffset] at word
  simp only [pointAt, Vector.getElem_ofFn, copy.memory, word]

def mulEntrySaved (s : CPU) := execute (callerEnter 384) s
def mulEntryPointers (s : CPU) := execute pointMulPointers (mulEntrySaved s)
def mulEntryBase (s : CPU) := execute pointMulBaseSnapshot (mulEntryPointers s)
def mulEntryNeutral (s : CPU) := execute neutralCode (mulEntryBase s)

private theorem mulEntry_shape (s : CPU) : pointMulEntry s = execute scalarIndexCode (mulEntryNeutral s) := by
  simp only [pointMulEntry, entryCode_shape, execute_append, mulEntryNeutral, mulEntryBase, mulEntryPointers, mulEntrySaved]

structure MulEntryView (s out : CPU) : Prop where
  stack : out.reg 2#5 = reservedStack s 384
  destination : out.reg 8#5 = s.reg 12#5
  scalar : out.reg 9#5 = s.reg 10#5
  index : out.reg 18#5 = 255#64
  neutralPoint : pointAt out (out.reg 2#5) = neutralBytes

private theorem saved_reg (s : CPU) (r : Reg) (different : r ≠ 2#5) : (mulEntrySaved s).reg r = s.reg r := by
  have regs := (caller_enter_execution s 384).1
  have same : (mulEntrySaved s).reg r = (s.put 2#5 (reservedStack s 384)).reg r := by
    unfold CPU.reg
    rw [show (mulEntrySaved s).regs = _ from regs]
  rw [same, Crypto.RISCV64.reg_put, if_neg different]
  split
  · rename_i isZero
    rw [isZero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem saved_sp (s : CPU) : (mulEntrySaved s).reg 2#5 = reservedStack s 384 := by
  have frame := (caller_enter_execution s 384).1
  unfold CPU.reg
  rw [show (mulEntrySaved s).regs = _ from frame]
  change (s.put 2#5 (reservedStack s 384)).reg 2#5 = _
  simp

private theorem pointer_registers (s : CPU) :
    let out := execute pointMulPointers s
    out.reg 8#5 = s.reg 12#5 ∧ out.reg 9#5 = s.reg 10#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [execute, pointMulPointers, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem pointMulEntry_initial (s : CPU) (baseAway : SnapshotDisjoint (mulEntryPointers s) 11#5 256) :
    MulEntryView s (pointMulEntry s) := by
  let ready := mulEntryPointers s
  let captured := mulEntryBase s
  let neutralized := mulEntryNeutral s
  let finish := pointMulEntry s
  have pointers := pointer_registers (mulEntrySaved s)
  have snapshot : PointSnapshot ready captured 11#5 256 16 := snapshot_effect ready 11#5 (by decide) 256 16 (by decide) baseAway
  have output := neutralCode_effect captured
  have indexStep : finish = (neutralized.advance 4).put 18#5 255#64 := by
    rw [show finish = _ from mulEntry_shape s]
    simp [scalarIndexCode, Crypto.Poly1305.RISCV64.scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    rw [show (mulEntryNeutral s).reg 0#5 = 0#64 from rfl, BitVec.zero_add]
  have memory : finish.mem = neutralized.mem := by rw [indexStep]; rfl
  have keep (r : Reg) (notIndex : r ≠ 18#5) : finish.reg r = neutralized.reg r := by
    rw [indexStep, Crypto.RISCV64.reg_put, if_neg notIndex, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  have stack : finish.reg 2#5 = captured.reg 2#5 := (keep _ (by decide)).trans output.stack
  refine ⟨stack.trans ((snapshot.preserved _ (by decide)).trans (pointers.2.2.trans (saved_sp s))),
    (keep _ (by decide)).trans (output.destination.trans ((snapshot.preserved _ (by decide)).trans
      (pointers.1.trans (saved_reg s _ (by decide))))),
    (keep _ (by decide)).trans (output.scalar.trans ((snapshot.preserved _ (by decide)).trans
      (pointers.2.1.trans (saved_reg s _ (by decide))))), ?_, ?_⟩
  · change finish.reg 18#5 = 255#64
    rw [indexStep]
    simp
  · rw [show (pointMulEntry s).reg 2#5 = captured.reg 2#5 from stack]
    have x := pointAt_agrees neutralized finish (captured.reg 2#5)
      (fun j => congrArg (fun m : Arm64.Memory => m.cells (captured.reg 2#5 + BitVec.ofNat 64 j.val)) memory)
    rw [show pointAt (pointMulEntry s) (captured.reg 2#5) = _ from x]
    exact neutralCode_reference captured

private theorem scalarIndex_mem (s : CPU) : (execute scalarIndexCode s).mem = s.mem := rfl

private theorem mulPointer_mem (s : CPU) : (execute pointMulPointers s).mem = s.mem := rfl

private theorem mulEntryShape_mem (s : CPU) : (pointMulEntry s).mem = (mulEntryNeutral s).mem := by
  rw [mulEntry_shape, scalarIndex_mem]

theorem mulEntryPointers_stack (s : CPU) : (mulEntryPointers s).reg 2#5 = reservedStack s 384 :=
  (pointer_registers (mulEntrySaved s)).2.2.trans (saved_sp s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMulEntry_basePoint (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 11#5 256) :
    pointAt (pointMulEntry s) ((pointMulEntry s).reg 2#5 + 256#64) =
      pointAt (mulEntryPointers s) ((mulEntryPointers s).reg 11#5) := by
  let ready := mulEntryPointers s
  let captured := mulEntryBase s
  have copied : PointSnapshot ready captured 11#5 256 16 := snapshot_effect ready 11#5 (by decide) 256 16 (by decide) disjoint
  have read : pointAt captured (snapshotBase ready 256) = pointAt ready (ready.reg 11#5) :=
    snapshot_reference ready 11#5 (by decide) 256 disjoint
  have sameStack : (pointMulEntry s).reg 2#5 = ready.reg 2#5 :=
    (pointMulEntry_initial s disjoint).stack.trans (mulEntryPointers_stack s).symm
  rw [sameStack, show ready.reg 2#5 + 256#64 = snapshotBase ready 256 from rfl, ← read]
  apply pointAt_agrees
  intro j
  rw [mulEntryShape_mem, show (mulEntryNeutral s).mem = _ from (neutralCode_effect captured).mem]
  apply writeWords_outside
  have stack := copied.preserved 2#5 (by decide)
  rw [show captured.reg 2#5 = ready.reg 2#5 from stack, snapshotBase,
    BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pointMulEntry_toPointers_outside (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 11#5 256)
    (p : Addr) (accumulator : 128 ≤ (p - reservedStack s 384).toNat)
    (copy : 128 ≤ (p - (reservedStack s 384 + 256#64)).toNat) :
    (pointMulEntry s).mem.cells p = (mulEntryPointers s).mem.cells p := by
  let ready := mulEntryPointers s
  let captured := mulEntryBase s
  have snapshot : PointSnapshot ready captured 11#5 256 16 :=
    snapshot_effect ready 11#5 (by decide) 256 16 (by decide) disjoint
  have neutralized := neutralCode_effect captured
  have stack := (snapshot.preserved 2#5 (by decide)).trans (mulEntryPointers_stack s)
  rw [mulEntryShape_mem, show (mulEntryNeutral s).mem = _ from neutralized.mem]
  rw [writeWords_outside _ _ _ _ _ (by rw [show captured.reg 2#5 = _ from stack]; exact accumulator)]
  rw [show captured.mem = _ from snapshot.memory]
  rw [writeWords_outside _ _ _ _ _ (by
    rw [snapshotBase, show ready.reg 2#5 = _ from mulEntryPointers_stack s]
    exact copy)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMulEntry_outside (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 11#5 256)
    (p : Addr) (accumulator : 128 ≤ (p - reservedStack s 384).toNat)
    (copy : 128 ≤ (p - (reservedStack s 384 + 256#64)).toNat)
    (saved : 104 ≤ (p - savedBase s).toNat) : (pointMulEntry s).mem.cells p = s.mem.cells p := by
  rw [pointMulEntry_toPointers_outside s disjoint p accumulator copy,
    show (mulEntryPointers s).mem = (mulEntrySaved s).mem from mulPointer_mem (mulEntrySaved s),
    show (mulEntrySaved s).mem = _ from (caller_enter_execution s 384).2.2]
  exact writeWords_outside _ _ _ _ _ saved

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMulEntry_savedWord (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 11#5 256)
    (i : Fin 13) : (pointMulEntry s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  rw [← caller_enter_saved s 384 i]
  apply read64_eq_of_cells
  intro j
  let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have base : savedBase s = reservedStack s 384 + BitVec.ofNat 64 384 := by
    unfold savedBase reservedStack
    rw [show BitVec.ofNat 64 (384 + 112) = 112#64 + BitVec.ofNat 64 384 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have poff : p = reservedStack s 384 + BitVec.ofNat 64 (384 + 8 * i.val + j.val) := by
    simp only [p, base, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have accumulator : 128 ≤ (p - reservedStack s 384).toNat := by
    rw [poff, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    omega
  have afterCopy : p = reservedStack s 384 + 256#64 + BitVec.ofNat 64 (128 + 8 * i.val + j.val) := by
    rw [poff, BitVec.add_assoc]
    change _ = reservedStack s 384 + (BitVec.ofNat 64 256 + BitVec.ofNat 64 (128 + 8 * i.val + j.val))
    rw [← BitVec.ofNat_add, ← Nat.add_assoc, ← Nat.add_assoc]
  have copy : 128 ≤ (p - (reservedStack s 384 + 256#64)).toNat := by
    rw [afterCopy, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    omega
  exact pointMulEntry_toPointers_outside s disjoint p accumulator copy

private theorem mulPointer_base (s : CPU) : (execute pointMulPointers s).reg 11#5 = s.reg 11#5 := by
  simp (config := {decide := true}) [execute, pointMulPointers, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg]

theorem mulEntryPointers_baseReg (s : CPU) : (mulEntryPointers s).reg 11#5 = s.reg 11#5 :=
  (mulPointer_base (mulEntrySaved s)).trans (saved_reg s _ (by decide))

theorem mulEntryPointers_baseInput (s : CPU) (isolated : ∀ j : Fin 128,
    104 ≤ (s.reg 11#5 + BitVec.ofNat 64 j.val - savedBase s).toNat) :
    pointAt (mulEntryPointers s) ((mulEntryPointers s).reg 11#5) = pointAt s (s.reg 11#5) := by
  rw [mulEntryPointers_baseReg]
  apply pointAt_agrees
  intro j
  rw [show (mulEntryPointers s).mem = (mulEntrySaved s).mem from mulPointer_mem (mulEntrySaved s),
    show (mulEntrySaved s).mem = _ from (caller_enter_execution s 384).2.2]
  exact writeWords_outside _ _ _ 13 _ (isolated j)

end Crypto.Ed25519.PointMul.RISCV64
