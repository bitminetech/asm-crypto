import Proofs.X25519.X86Round

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X25519.Invert.ARM64 (translated_difference)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure LoopStart (base : Val) (authority : Authority) (scalar : Nat) (i : Fin 255)
    (previous : Bool) (s : Cpu) : Prop where
  pc : s.rip = base + 231#64
  index : s.regs.get .r12 = BitVec.ofNat 64 i.val
  bit : s.regs.get .r13 = BitVec.ofNat 64 previous.toNat
  ready : WorkReady base authority s
  words : ∀ j : Fin 4, s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * j.val)) =
    scalarLimb scalar j.val

private theorem index_bound (i : Fin 255) : i.val / 64 < 4 := by have := i.isLt; omega

private theorem scalar_outside_field (sp : Val) (slot : Slot) (j : Nat) (fit : j < 32) :
    32 ≤ ((sp + BitVec.ofNat 64 j) - (sp + BitVec.ofNat 64 slot.offset)).toNat := by
  have bounds : 32 ≤ slot.offset ∧ slot.offset ≤ 480 := by cases slot <;> decide
  rw [translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : slot.offset < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - slot.offset + j < 2 ^ 64)]
  omega

private theorem scalar_outside_stack (sp : Val) (j : Nat) (fit : j < 32) :
    80 ≤ ((sp + BitVec.ofNat 64 j) - (sp - 80#64)).toNat := by
  rw [BitVec.sub_eq_add_neg sp, translated_difference, BitVec.sub_eq_add_neg, BitVec.neg_neg,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  change 80 ≤ (j + 80) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : j + 80 < 2 ^ 64)]
  omega

theorem RoundRun.keeps_scalar {base : Val} {authority : Authority} {s out : Cpu}
    {scalar : Nat} {i : Fin 255} {previous : Bool} (run : RoundRun base authority s out scalar i previous)
    (j : Fin 4) :
    out.mem.readSize .q (out.regs.get .rsp + BitVec.ofNat 64 (8 * j.val)) =
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * j.val)) := by
  rw [run.sp, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro k
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit : 8 * j.val + k.val < 32 := by have := j.isLt; have := k.isLt; omega
  exact run.cells _ (fun slot => scalar_outside_field _ slot _ fit) (scalar_outside_stack _ _ fit)

theorem count_down (n : Nat) (fit : n + 1 < 255) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have small : n + 1 < 2 ^ 64 := by omega
  have low : n < 2 ^ 64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt low]
  change (2 ^ 64 - 1 + (n + 1)) % 2 ^ 64 = n
  have split : 2 ^ 64 - 1 + (n + 1) = n + 2 ^ 64 := by omega
  rw [split, Nat.add_mod_right, Nat.mod_eq_of_lt low]

inductive LoopRun (base : Val) (authority : Authority) (scalar : Nat) :
    Nat → Bool → Cpu → Bool → Cpu → Prop where
  | last {previous : Bool} {s out : Cpu} (round : RoundRun base authority s out scalar 0 previous) :
      LoopRun base authority scalar 0 previous s (scalar.testBit 0) out
  | more {n : Nat} {previous last : Bool} {s middle out : Cpu} (fit : n + 1 < 255)
      (first : RoundRun base authority s middle scalar ⟨n + 1, fit⟩ previous)
      (tail : LoopRun base authority scalar n (scalar.testBit (n + 1)) middle last out) :
      LoopRun base authority scalar (n + 1) previous s last out

theorem LoopRun.refines {base : Val} {authority : Authority} {scalar n : Nat} {s out : Cpu}
    {previous last : Bool} (run : LoopRun base authority scalar n previous s last out) :
    project (fieldImage out).residues last =
      ladderRemaining scalar ((fieldImage s).residues .u) (n + 1) (project (fieldImage s).residues previous) := by
  induction run with
  | last round => exact round.points
  | more _ first _ ih => exact ih.trans (advance_reference first.u first.points)

theorem run_ladder_loop {base : Val} {authority : Authority} (scalar n : Nat) (fits : n < 255)
    (previous : Bool) (s : Cpu) (start : LoopStart base authority scalar ⟨n, fits⟩ previous s) :
    ∃ out last, LoopRun base authority scalar n previous s last out ∧ WorkReady base authority out ∧
      out.rip = base + 809#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .r13 = BitVec.ofNat 64 last.toNat := by
  induction n generalizing previous s with
  | zero =>
    let i : Fin 255 := ⟨0, fits⟩
    have limb : s.readMem .q (limbAddress s i.val) = scalarLimb scalar (i.val / 64) :=
      start.words ⟨i.val / 64, index_bound i⟩
    obtain ⟨out, round⟩ := run_round scalar i previous start.pc start.ready start.index start.bit limb
    exact ⟨out, scalar.testBit 0, .last round, round.ready, round.pc, round.sp, round.previousBit⟩
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have limb : s.readMem .q (limbAddress s i.val) = scalarLimb scalar (i.val / 64) :=
      start.words ⟨i.val / 64, index_bound i⟩
    obtain ⟨middle, round⟩ := run_round scalar i previous start.pc start.ready start.index start.bit limb
    have positive : 0 < n + 1 := by omega
    have step : LoopStart base authority scalar ⟨n, by omega⟩ (scalar.testBit (n + 1)) middle :=
      ⟨by simpa only [if_pos positive] using round.pc, round.count.trans (count_down n fits),
        round.previousBit, round.ready, fun j => (round.keeps_scalar j).trans (start.words j)⟩
    obtain ⟨out, last, closure, ready, pc, sp, bit⟩ := ih (by omega) _ _ step
    exact ⟨out, last, .more fits round closure, ready, pc, sp.trans round.sp, bit⟩

end Crypto.X25519.Ladder.X86_64
