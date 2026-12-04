import Proofs.X25519.RISCV64Round

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X25519.Invert.ARM64 (translated_difference)

structure LoopHead (base : Addr) (key : Nat) (i : Fin 255) (previous : Bool) (s : CPU) : Prop where
  pc : s.pc = base + 170#64
  counter : s.reg 19 = BitVec.ofNat 64 i.val
  prior : s.reg 20 = BitVec.ofNat 64 previous.toNat
  reserved : (⟨s.reg 2, 512⟩ : Region).Valid
  scalar : ∀ j : Fin 4, s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * j.val)) = scalarLimb key j.val

private theorem word_index (i : Fin 255) : i.val / 64 < 4 := by have := i.isLt; omega

private theorem scalar_outside_field (sp : Addr) (slot : Slot) (j : Nat) (fit : j < 32) :
    32 ≤ ((sp + BitVec.ofNat 64 j) - (sp + BitVec.ofNat 64 slot.offset)).toNat := by
  have bounds : 32 ≤ slot.offset ∧ slot.offset ≤ 480 := by cases slot <;> decide
  rw [translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : slot.offset < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - slot.offset + j < 2 ^ 64)]
  omega

private theorem scalar_outside_scratch (sp : Addr) (j : Nat) (fit : j < 32) :
    64 ≤ ((sp + BitVec.ofNat 64 j) - (sp - 64#64)).toNat := by
  rw [BitVec.sub_eq_add_neg sp, translated_difference, BitVec.sub_eq_add_neg, BitVec.neg_neg,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  change 64 ≤ (j + 64) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : j + 64 < 2 ^ 64)]
  omega

theorem RoundRun.scalar {base : Addr} {s out : CPU}
    {key : Nat} {i : Fin 255} {previous : Bool} (run : RoundRun base s out key i previous)
    (j : Fin 4) :
    out.mem.read64 (out.reg 2 + BitVec.ofNat 64 (8 * j.val)) =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * j.val)) := by
  rw [run.stack]
  apply read64_eq_of_cells
  intro k
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit : 8 * j.val + k.val < 32 := by have := j.isLt; have := k.isLt; omega
  exact run.frame _ (fun slot => scalar_outside_field _ slot _ fit) (scalar_outside_scratch _ _ fit)

theorem predecessor (n : Nat) (fits : n + 1 < 255) :
    BitVec.ofNat 64 (n + 1) - (1 : Addr) = BitVec.ofNat 64 n := by
  have h : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  exact h

inductive LoopRun (base : Addr) (key : Nat) : Nat → Bool → CPU → Bool → CPU → Prop where
  | last {previous : Bool} {s out : CPU} (round : RoundRun base s out key 0 previous) :
      LoopRun base key 0 previous s (key.testBit 0) out
  | more {n : Nat} {previous last : Bool} {s middle out : CPU} (fit : n + 1 < 255)
      (first : RoundRun base s middle key ⟨n + 1, fit⟩ previous)
      (tail : LoopRun base key n (key.testBit (n + 1)) middle last out) :
      LoopRun base key (n + 1) previous s last out

theorem LoopRun.refines {base : Addr} {key n : Nat} {s out : CPU}
    {previous last : Bool} (run : LoopRun base key n previous s last out) :
    project (fieldImage out).residues last =
      ladderRemaining key ((fieldImage s).residues .u) (n + 1) (project (fieldImage s).residues previous) := by
  induction run with
  | last round => exact round.points
  | more _ first _ ih => exact ih.trans (advance_reference first.coordinate first.points)

theorem run_ladder {base : Addr} (even : base.toNat % 2 = 0) (key n : Nat) (fits : n < 255)
    (previous : Bool) (s : CPU) (start : LoopHead base key ⟨n, fits⟩ previous s) :
    ∃ out last, LoopRun base key n previous s last out ∧ out.pc = base + 404#64 ∧
      out.reg 2 = s.reg 2 ∧ out.reg 20 = BitVec.ofNat 64 last.toNat ∧ out.reg 18 = s.reg 18 := by
  induction n generalizing previous s with
  | zero =>
    let i : Fin 255 := ⟨0, fits⟩
    have limb : s.mem.read64 (limbAddress s i.val) = scalarLimb key (i.val / 64) :=
      start.scalar ⟨i.val / 64, word_index i⟩
    obtain ⟨out, round⟩ := run_round key i previous start.pc even start.reserved start.counter start.prior limb
    exact ⟨out, key.testBit 0, .last round, round.pc, round.stack, round.prior, round.destination⟩
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have limb : s.mem.read64 (limbAddress s i.val) = scalarLimb key (i.val / 64) :=
      start.scalar ⟨i.val / 64, word_index i⟩
    obtain ⟨middle, round⟩ := run_round key i previous start.pc even start.reserved start.counter start.prior limb
    have positive : 0 < n + 1 := by omega
    have next : LoopHead base key ⟨n, by omega⟩ (key.testBit (n + 1)) middle :=
      ⟨by simpa only [if_pos positive] using round.pc, round.counter.trans (predecessor n fits),
        round.prior, by rw [round.stack]; exact start.reserved, fun j => (round.scalar j).trans (start.scalar j)⟩
    obtain ⟨out, last, path, pc, stack, bit, dest⟩ := ih (by omega) _ _ next
    exact ⟨out, last, .more fits round path, pc, stack.trans round.stack, bit, dest.trans round.destination⟩

end Crypto.X25519.Ladder.RISCV64
