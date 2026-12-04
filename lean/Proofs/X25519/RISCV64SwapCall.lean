import Proofs.X25519.RISCV64PreparedFrame
import Proofs.X25519.RISCV64ScalarLeaves
import Proofs.X25519.ARM64SwapCall
import Proofs.X25519.ARM64SwapResources
import Proofs.X25519Cswap.RISCV64Replay

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute Replay loaded CodeGrants)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519Cswap (FieldRegions memoryWord wordOffset maskWord)
open Crypto.X25519.Ladder.ARM64 (exchangeSlots absent_from_slot slot_valid different_slots)

private theorem readWords_eq_of_words {memoryA memoryB : Arm64.Memory} {a b : BitVec 64}
    (words : ∀ i : Fin 4, memoryWord memoryA a i.val = memoryWord memoryB b i.val) :
    readWords memoryA a = readWords memoryB b := by
  have lo : memoryA.read64 a = memoryB.read64 b := by
    simpa only [memoryWord, wordOffset, Fin.val_zero, Nat.mul_zero, BitVec.add_zero] using words 0
  have ml : memoryA.read64 (a + 8) = memoryB.read64 (b + 8) := words 1
  have mh : memoryA.read64 (a + 16) = memoryB.read64 (b + 16) := words 2
  have hi : memoryA.read64 (a + 24) = memoryB.read64 (b + 24) := words 3
  simp only [readWords, lo, ml, mh, hi]

theorem swap_values {before entered out : CPU} {left right : Slot} {swap : Bool}
    (different : left ≠ right) (mem : entered.mem = before.mem) (stack : out.reg 2 = before.reg 2)
    (arg0 : entered.reg 10 = before.reg 2 + BitVec.ofNat 64 left.offset)
    (arg1 : entered.reg 11 = before.reg 2 + BitVec.ofNat 64 right.offset)
    (effect : Crypto.X25519Cswap.RISCV64.SerialResult entered swap out) :
    fieldImage out = exchangeSlots (fieldImage before) left right swap := by
  unfold fieldImage
  rw [stack]
  funext slot
  by_cases isLeft : slot = left
  · subst slot
    have step (i : Fin 4) := effect.left i
    simp only [Crypto.X25519Cswap.RISCV64.referenceOutput, Crypto.Reference.x25519Cswap,
      arg0, arg1, mem] at step
    cases swap with
    | false =>
      have unchanged := readWords_eq_of_words (fun i => by simpa only [if_false] using step i)
      simp only [exchangeSlots, Bool.false_eq_true, if_false, ARM64.fieldImage, unchanged]
    | true =>
      have switched := readWords_eq_of_words (fun i => by simpa only [if_true] using step i)
      simp only [exchangeSlots, if_true, FieldImage.store, if_neg different,
        ARM64.fieldImage, switched]
  · by_cases isRight : slot = right
    · subst slot
      have step (i : Fin 4) := effect.right i
      simp only [Crypto.X25519Cswap.RISCV64.referenceOutput, Crypto.Reference.x25519Cswap,
        arg0, arg1, mem] at step
      cases swap with
      | false =>
        have unchanged := readWords_eq_of_words (fun i => by simpa only [if_false] using step i)
        simp only [exchangeSlots, Bool.false_eq_true, if_false, ARM64.fieldImage, unchanged]
      | true =>
        have switched := readWords_eq_of_words (fun i => by simpa only [if_true] using step i)
        simp only [exchangeSlots, if_true, FieldImage.store, ARM64.fieldImage, switched]
    · have same (i : Nat) (inside : i < 32) :
          out.mem.cells ((before.reg 2) + BitVec.ofNat 64 (slot.offset + i)) =
            before.mem.cells ((before.reg 2) + BitVec.ofNat 64 (slot.offset + i)) := by
        rw [← mem]
        apply effect.frame
        · rw [arg0]; exact absent_from_slot isLeft inside
        · rw [arg1]; exact absent_from_slot isRight inside
      have unchanged := ARM64.slotWords_of_cells before.mem out.mem (before.reg 2) slot same
      have retained : ARM64.fieldImage out.mem (before.reg 2) slot =
          ARM64.fieldImage before.mem (before.reg 2) slot :=
        congrArg Crypto.X25519.Add.Words.bytes unchanged
      cases swap <;> simpa only [exchangeSlots, FieldImage.store, isLeft, isRight, Bool.false_eq_true,
        if_true, if_false] using retained


structure SwapCall (base : Addr) (i : Fin 24) (left right : Slot) (swap : Bool) (before after : CPU) : Prop where
  values : fieldImage after = exchangeSlots (fieldImage before) left right swap
  ret : after.pc = base + BitVec.ofNat 64 (callOffset i) + 4
  kept : ∀ r, holdsWorkRegister r → after.reg r = before.reg r
  frame : ∀ p,
    ¬(Crypto.X25519Cswap.fieldRegion (before.reg 2 + BitVec.ofNat 64 left.offset)).Contains p →
    ¬(Crypto.X25519Cswap.fieldRegion (before.reg 2 + BitVec.ofNat 64 right.offset)).Contains p →
    after.mem.cells p = before.mem.cells p

theorem swap_value {base : Addr} {i : Fin 24} {s : CPU} (args : CallEffect base i s)
    (left right : Slot) (plan : argumentsAt i = ⟨.cswap, [left, right], true⟩)
    (different : left ≠ right) (stack : (⟨s.reg 2, 512⟩ : Region).Valid)
    (link : (base + BitVec.ofNat 64 (callOffset i) + 4).toNat % 2 = 0)
    (mask : s.reg 9 = maskWord swap) :
    SwapCall base i left right swap s (execute Crypto.X25519Cswap.RISCV64.code (called i s)) := by
  have arg0 : (called i s).reg 10 = s.reg 2 + BitVec.ofNat 64 left.offset :=
    args.arguments 0 left (by rw [plan]; rfl)
  have arg1 : (called i s).reg 11 = s.reg 2 + BitVec.ofNat 64 right.offset :=
    args.arguments 1 right (by rw [plan]; rfl)
  have layout : FieldRegions ((called i s).reg 10) ((called i s).reg 11) := by
    rw [arg0, arg1]
    exact ⟨slot_valid left stack, slot_valid right stack, different_slots different⟩
  have serial := Crypto.X25519Cswap.RISCV64.serial_result (called i s) swap layout
    (args.link ▸ link) ((args.mask (by rw [plan])).trans mask)
  have kept (r : Reg) (fixed : holdsWorkRegister r) :
      (execute Crypto.X25519Cswap.RISCV64.code (called i s)).reg r = s.reg r := by
    have safe : r ∈ Crypto.X25519Cswap.RISCV64.savedRegs ∧ r ≠ 1 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 := by
      simp only [holdsWorkRegister, List.mem_cons, List.not_mem_nil, or_false] at fixed
      rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (serial.saved r safe.1).trans (call_keeps s i r safe.2)
  refine ⟨swap_values different args.memory (kept 2 (by simp [holdsWorkRegister])) arg0 arg1 serial,
    serial.returns.trans args.link, kept, ?_⟩
  intro p offLeft offRight
  have unused := serial.frame p (arg0 ▸ offLeft) (arg1 ▸ offRight)
  rwa [args.memory] at unused

end Crypto.X25519.Ladder.RISCV64
