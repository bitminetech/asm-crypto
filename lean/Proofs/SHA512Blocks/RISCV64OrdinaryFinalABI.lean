import Proofs.SHA512Blocks.RISCV64OrdinaryFinalFrame
import Proofs.SHA512OneShot.RISCV64CallABI

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute callerLeave savedBase caller_enter_saved)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult restoreCall_abi)
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.RISCV64 (forwardEven)

abbrev ordinaryFinalOut {base : Addr} (c : Invocation base) :=
  execute (callerLeave 0) (ordinaryFinalStatus c)

theorem ordinaryFinalSaveBase {base : Addr} (c : Invocation base) :
    savedBase (arbitraryFinalEntry c.view c.message.bytes.size) = c.view.reg 2#5 - 432#64 := by
  rw [savedBase, (ordinaryFinalEntry c).stack, BitVec.sub_sub]
  rfl

private theorem finalSlotSafe (sp : Addr) (i : Fin 13) (j : Fin 8) :
    let p := sp - 432#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    752 ≤ (p - (sp - 1184#64)).toNat ∧ 8 ≤ (p - (sp - 432#64 + 104#64)).toNat ∧
      64 ≤ (p - (sp - 320#64)).toNat ∧ 128 ≤ (p - (sp - 320#64 + 72#64)).toNat := by
  have delta (x a b : Addr) : x + a - (x + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      x + a = a + x := by ac_rfl
      _ = (a - b + b) + x := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (x + b) := by ac_rfl
  simp only [wordOffset, BitVec.sub_eq_add_neg sp, BitVec.add_assoc, delta]
  revert i j
  decide +kernel

private theorem savedSlotInFrame {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    c.memory.frame.Contains (savedBase (arbitraryFinalEntry c.view c.message.bytes.size) + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  have point : savedBase (arbitraryFinalEntry c.view c.message.bytes.size) = c.memory.frame.base + 752#64 := by
    rw [ordinaryFinalSaveBase c]
    change c.view.reg 2#5 - 432#64 = c.view.reg 2#5 - 1184#64 + 752#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [point, wordOffset, BitVec.add_assoc, BitVec.add_assoc,
    ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.caller.memory.frameValid _ (by
    have := i.isLt
    have := j.isLt
    change 752 + (8 * i.val + j.val) < 1184
    omega)

private theorem stackSlotGaps (sp out saved : Addr) (i : Fin 13) (j : Fin 8)
    (atSaved : saved = sp - 432#64)
    (outside : 64 ≤ (saved + wordOffset i.val + BitVec.ofNat 64 j.val - out).toNat) :
    FinalBodyGaps sp out (saved + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  subst saved
  obtain ⟨stack, count, hash, payload⟩ := finalSlotSafe sp i j
  exact ⟨stack, count, hash, payload, outside⟩

private abbrev finalSavedByteAddr {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :=
  savedBase (arbitraryFinalEntry c.view c.message.bytes.size) + wordOffset i.val + BitVec.ofNat 64 j.val

set_option maxRecDepth 8192 in
private theorem finalSavedGaps {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) (finalSavedByteAddr c i j) := by
  have data : 64 ≤ (finalSavedByteAddr c i j - c.view.reg 11#5).toNat :=
    caller_outside_delta c.memory.digest c.caller.memory.digestValid (finalSavedByteAddr c i j)
      (fun hit => c.caller.memory.digestFrame _ ⟨hit, savedSlotInFrame c i j⟩)
  exact stackSlotGaps (c.view.reg 2#5) (c.view.reg 11#5)
    (savedBase (arbitraryFinalEntry c.view c.message.bytes.size)) i j (ordinaryFinalSaveBase c) data

attribute [local irreducible] emitFinal

private abbrev finalBodyCPU {base : Addr} (c : Invocation base) := emitFinal (lastReturned (lengthEntry c))
private abbrev finalCallerCPU {base : Addr} (c : Invocation base) := arbitraryFinalEntry c.view c.message.bytes.size
private def finalWordAddress {base : Addr} (c : Invocation base) (i : Fin 13) : Crypto.Poly1305.Word :=
  savedBase (finalCallerCPU c) + wordOffset i.val
private def finalWordValue {base : Addr} (c : Invocation base) (i : Fin 13) : Addr :=
  (finalCallerCPU c).reg (frameSlot i.val).register

private theorem finalByteGaps {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) (finalWordAddress c i + BitVec.ofNat 64 j.val) :=
  finalSavedGaps c i j

private theorem finalSavedCell {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    (emitFinal (lastReturned (lengthEntry c))).mem.cells (finalWordAddress c i + BitVec.ofNat 64 j.val) =
      (markEntry c).mem.cells (finalWordAddress c i + BitVec.ofNat 64 j.val) :=
  ordinaryFinalBodyKeepsCell c (finalWordAddress c i + BitVec.ofNat 64 j.val) (finalByteGaps c i j)

private theorem finalFrameAddress (sp : Addr) : sp - 1184#64 + 752#64 = sp - 432#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem finalBodyStack {base : Addr} (c : Invocation base) :
    (finalBodyCPU c).reg 2#5 = savedBase (finalCallerCPU c) :=
  (ordinaryEmittedGeometry c).2.trans ((finalFrameAddress (c.view.reg 2#5)).trans (ordinaryFinalSaveBase c).symm)

private theorem finalInitialSavedWord {base : Addr} (c : Invocation base) (i : Fin 13) :
    (markEntry c).mem.read64 (finalWordAddress c i) = finalWordValue c i :=
  caller_enter_saved (finalCallerCPU c) 0 i

private theorem savedWordFromCells (after before : Arm64.Memory) (address : Crypto.Poly1305.Word) (expected : Addr)
    (cells : ∀ j : Fin 8, after.cells (address + BitVec.ofNat 64 j.val) =
      before.cells (address + BitVec.ofNat 64 j.val))
    (initial : before.read64 address = expected) : after.read64 address = expected :=
  (@read64_eq_of_cells after before address cells).trans initial

private theorem finalBodySavedWord {base : Addr} (c : Invocation base) (i : Fin 13) :
    (emitFinal (lastReturned (lengthEntry c))).mem.read64 (finalWordAddress c i) = finalWordValue c i :=
  savedWordFromCells (emitFinal (lastReturned (lengthEntry c))).mem (markEntry c).mem (finalWordAddress c i)
    (finalWordValue c i) (@finalSavedCell base c i) (@finalInitialSavedWord base c i)

private theorem finalEvenLink {base : Addr} (c : Invocation base) :
    ((finalCallerCPU c).reg 1#5).toNat % 2 = 0 :=
  Eq.mpr (congrArg (fun (p : Addr) => p.toNat % 2 = 0) (ordinaryFinalEntry c).link)
    (forwardEven base 54 (by have := c.caller.imageAligned; omega) (by decide))

set_option maxRecDepth 16384 in
theorem ordinaryFinalABI {base : Addr} (c : Invocation base) :
    CallABIResult (finalCallerCPU c) (ordinaryFinalOut c) :=
  restoreCall_abi (finalCallerCPU c) (finalBodyCPU c) (finalBodyStack c) (finalBodySavedWord c) (finalEvenLink c)

end Crypto.SHA512Blocks.RISCV64.Caller
