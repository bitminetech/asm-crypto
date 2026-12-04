import Proofs.X25519.ARM64CallFrame
import Proofs.X25519Invert.ARM64EntryValue


namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.X25519.Invert.ARM64 (translated_difference)
open Crypto.X25519Cswap (fieldRegion)

private theorem scalar_apart_from_slot (sp : BitVec 64) (slot : Slot) (i : Nat) (inside : i < 32) :
    32 ≤ ((sp + BitVec.ofNat 64 i) - (sp + BitVec.ofNat 64 slot.offset)).toNat := by
  have range : 32 ≤ slot.offset ∧ slot.offset ≤ 480 := by cases slot <;> decide +kernel
  rw [translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : slot.offset < 2 ^ 64)]
  have near : 2 ^ 64 - slot.offset + i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt near]
  omega

private theorem scalar_apart_from_callee (sp : BitVec 64) (i : Nat) (inside : i < 32) :
    64 ≤ ((sp + BitVec.ofNat 64 i) - (sp - 64#64)).toNat := by
  rw [BitVec.sub_eq_add_neg sp, translated_difference, BitVec.sub_eq_add_neg, BitVec.neg_neg,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  change 64 ≤ (i + 64) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : i + 64 < 2 ^ 64)]
  omega

private theorem scalar_outside_slot (sp : BitVec 64) (slot : Slot) (i : Nat) (within : i < 32) :
    ¬ (fieldRegion (sp + BitVec.ofNat 64 slot.offset)).Contains (sp + BitVec.ofNat 64 i) := by
  intro hit
  obtain ⟨j, address⟩ := disclosure_region_offset _ _ hit
  change sp + BitVec.ofNat 64 i = (sp + BitVec.ofNat 64 slot.offset) + BitVec.ofNat 64 j.val at address
  have distance := scalar_apart_from_slot sp slot i within
  rw [address, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have h := j.isLt; change j.val < 32 at h; omega)]
    at distance
  exact Nat.not_lt_of_ge distance j.isLt

theorem InvokedSwap.scalar_cells {base : BitVec 64} {i : Fin 24}
    {s out : Arm64.State} {left right : Slot} {swap : Bool}
    (run : InvokedSwap base i left right swap s out) (j : Nat) (within : j < 32) :
    out.mem.cells (s.sp + BitVec.ofNat 64 j) = s.mem.cells (s.sp + BitVec.ofNat 64 j) := by
  let prepared := runDecoded (planAt i).prepare s
  have arg : (planAt i).arguments s prepared := ((planAt i).prepare_effect s).1
  rw [run.first] at arg
  obtain ⟨⟨a0, a1⟩, _⟩ := arg
  have leftAddr : (swapPrepared i s).readReg64 .x0 = s.sp + BitVec.ofNat 64 left.offset :=
    ((callee_registers i _).2.1).trans a0
  have rightAddr : (swapPrepared i s).readReg64 .x1 = s.sp + BitVec.ofNat 64 right.offset :=
    ((callee_registers i _).2.2.1).trans a1
  have leftOut : ¬ (fieldRegion ((swapPrepared i s).readReg64 .x0)).Contains
      (s.sp + BitVec.ofNat 64 j) := by rw [leftAddr]; exact scalar_outside_slot s.sp left j within
  have rightOut : ¬ (fieldRegion ((swapPrepared i s).readReg64 .x1)).Contains
      (s.sp + BitVec.ofNat 64 j) := by rw [rightAddr]; exact scalar_outside_slot s.sp right j within
  exact (run.effect.frame _ leftOut rightOut).trans
    (congrArg (fun m : Arm64.Memory => m.cells (s.sp + BitVec.ofNat 64 j)) (swapPrepared_memory i s))

theorem WorkCalls.scalar_cells {base : BitVec 64} {start n : Nat} {s out : Arm64.State}
    (calls : WorkCalls base start n s out) (j : Nat) (within : j < 32) :
    out.mem.cells (s.sp + BitVec.ofNat 64 j) = s.mem.cells (s.sp + BitVec.ofNat 64 j) := by
  induction calls with
  | nil => rfl
  | @cons index count s middle out inside front _ ih =>
    obtain ⟨_, _, _, _, _, effect, _⟩ := front.lowered
    have later : out.mem.cells (s.sp + BitVec.ofNat 64 j) = middle.mem.cells (s.sp + BitVec.ofNat 64 j) := by
      simpa only [effect.sp] using ih
    exact later.trans (effect.cells _ (scalar_apart_from_slot s.sp _ j within)
      (scalar_apart_from_callee s.sp j within))

theorem store_keeps_scalar (memory : Arm64.Memory) (sp : BitVec 64) (slot : Slot)
    (value : Crypto.X25519.Add.Words) :
    CellsOnRange (Crypto.X25519.Add.ARM64.storeWords memory (sp + BitVec.ofNat 64 slot.offset) value)
      memory sp 32 := by
  intro j bound
  rw [Crypto.X25519.Invert.ARM64.storeWords_eq]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (scalar_apart_from_slot sp slot j bound)

end Crypto.X25519.Ladder.ARM64
