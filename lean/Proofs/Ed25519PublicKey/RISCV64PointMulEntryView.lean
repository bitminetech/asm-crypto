import Proofs.Ed25519PublicKey.RISCV64PointInitReference
import Proofs.Ed25519PublicKey.RISCV64PointSnapshotReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey (neutral)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def mulEntrySaved (s : CPU) := execute (callerEnter 384) s
def mulEntryPointers (s : CPU) := execute pointMulPointers (mulEntrySaved s)
def mulEntryBase (s : CPU) := execute pointMulBaseSnapshot (mulEntryPointers s)
def mulEntryNeutral (s : CPU) := execute neutralCode (mulEntryBase s)

private theorem mulEntry_shape (s : CPU) : pointMulEntry s = execute scalarIndexCode (mulEntryNeutral s) := by
  simp only [pointMulEntry, pointMulEntryCode, execute_append, mulEntryNeutral, mulEntryBase, mulEntryPointers, mulEntrySaved]

structure MulEntryView (s out : CPU) : Prop where
  stack : out.reg 2#5 = reservedStack s 384
  destination : out.reg 8#5 = s.reg 10#5
  scalar : out.reg 9#5 = s.reg 11#5
  index : out.reg 18#5 = 255#64
  neutralPoint : (pointAt out (out.reg 2#5)).point = neutral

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
    out.reg 8#5 = s.reg 10#5 ∧ out.reg 9#5 = s.reg 11#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [execute, pointMulPointers, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem pointMulEntry_initial (s : CPU) (baseAway : SnapshotDisjoint (mulEntryPointers s) 12#5 256) :
    MulEntryView s (pointMulEntry s) := by
  let ready := mulEntryPointers s
  let captured := mulEntryBase s
  let neutralized := mulEntryNeutral s
  let finish := pointMulEntry s
  have pointers := pointer_registers (mulEntrySaved s)
  have snapshot : PointSnapshot ready captured 12#5 256 16 := snapshot_effect ready 12#5 (by decide) 256 16 (by decide) baseAway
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
theorem pointMulEntry_basePoint (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 12#5 256) :
    pointAt (pointMulEntry s) ((pointMulEntry s).reg 2#5 + 256#64) =
      pointAt (mulEntryPointers s) ((mulEntryPointers s).reg 12#5) := by
  let ready := mulEntryPointers s
  let captured := mulEntryBase s
  have copied : PointSnapshot ready captured 12#5 256 16 := snapshot_effect ready 12#5 (by decide) 256 16 (by decide) disjoint
  have read : pointAt captured (snapshotBase ready 256) = pointAt ready (ready.reg 12#5) :=
    snapshot_reference ready 12#5 (by decide) 256 disjoint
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
private theorem pointMulEntry_toPointers_outside (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (p : Addr) (accumulator : 128 ≤ (p - reservedStack s 384).toNat)
    (copy : 128 ≤ (p - (reservedStack s 384 + 256#64)).toNat) :
    (pointMulEntry s).mem.cells p = (mulEntryPointers s).mem.cells p := by
  let ready := mulEntryPointers s
  let captured := mulEntryBase s
  have snapshot : PointSnapshot ready captured 12#5 256 16 :=
    snapshot_effect ready 12#5 (by decide) 256 16 (by decide) disjoint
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
theorem pointMulEntry_outside (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (p : Addr) (accumulator : 128 ≤ (p - reservedStack s 384).toNat)
    (copy : 128 ≤ (p - (reservedStack s 384 + 256#64)).toNat)
    (saved : 104 ≤ (p - savedBase s).toNat) : (pointMulEntry s).mem.cells p = s.mem.cells p := by
  rw [pointMulEntry_toPointers_outside s disjoint p accumulator copy,
    show (mulEntryPointers s).mem = (mulEntrySaved s).mem from mulPointer_mem (mulEntrySaved s),
    show (mulEntrySaved s).mem = _ from (caller_enter_execution s 384).2.2]
  exact writeWords_outside _ _ _ _ _ saved

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMulEntry_savedWord (s : CPU) (disjoint : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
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

private theorem mulPointer_base (s : CPU) : (execute pointMulPointers s).reg 12#5 = s.reg 12#5 := by
  simp (config := {decide := true}) [execute, pointMulPointers, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg]

theorem mulEntryPointers_baseReg (s : CPU) : (mulEntryPointers s).reg 12#5 = s.reg 12#5 :=
  (mulPointer_base (mulEntrySaved s)).trans (saved_reg s _ (by decide))

theorem mulEntryPointers_baseInput (s : CPU) (isolated : ∀ j : Fin 128,
    104 ≤ (s.reg 12#5 + BitVec.ofNat 64 j.val - savedBase s).toNat) :
    pointAt (mulEntryPointers s) ((mulEntryPointers s).reg 12#5) = pointAt s (s.reg 12#5) := by
  rw [mulEntryPointers_baseReg]
  apply pointAt_agrees
  intro j
  rw [show (mulEntryPointers s).mem = (mulEntrySaved s).mem from mulPointer_mem (mulEntrySaved s),
    show (mulEntrySaved s).mem = _ from (caller_enter_execution s 384).2.2]
  exact writeWords_outside _ _ _ 13 _ (isolated j)

end Crypto.Ed25519.PublicKey.RISCV64
