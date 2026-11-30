import Proofs.ChaCha20.RISCV64XorStep

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open Crypto.ARM64.Imported (address_reconstruct)

def CopyWidth.guard : CopyWidth → List Op
  | .word => guardCopyWord
  | .byte => [guardCopyByte]

def CopyWidth.exitDistance : CopyWidth → Addr
  | .word => 32#64
  | .byte => -68#64

def CopyWidth.copyDistance : CopyWidth → Addr
  | .word => 6#64
  | .byte => 4#64

theorem copy_guard (w : CopyWidth) (s : CPU) :
    let t := execute w.guard s
    t.mem = s.mem ∧ source t = source s ∧ target t = target s ∧ scratch t = scratch s ∧
    leftInChunk t = leftInChunk s ∧
    t.pc = s.pc + (if (leftInChunk s).toNat < w.bytes then w.exitDistance else w.copyDistance) ∧
    ∀ r, r ≠ 5#5 → t.reg r = s.reg r := by
  cases w
  · let mid := (s.advance 2).put 5#5 8#64
    have keep (r : Reg) (other : r ≠ 5#5) : mid.reg r = s.reg r := by
      simp only [mid, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_neg other]
      split
      · rename_i e
        rw [e, Crypto.RISCV64.reg_zero]
      · rfl
    have constant : mid.reg 5#5 = 8#64 := by simp (config := { decide := true }) [mid]
    have mid6 : mid.reg 6#5 = leftInChunk s := keep _ (by decide)
    have width : Crypto.RISCV64.Branch.ltu.taken (leftInChunk s) 8#64 =
        decide ((leftInChunk s).toNat < 8) := rfl
    have done : execute guardCopyWord s =
        {mid with pc := s.pc + if (leftInChunk s).toNat < 8 then 32#64 else 6#64} := by
      change (if Crypto.RISCV64.Branch.ltu.taken (mid.reg 6#5) (mid.reg 5#5)
        then {mid with pc := mid.pc + 30#64} else mid.advance 4) = _
      rw [constant, mid6, width]
      by_cases cut : (leftInChunk s).toNat < 8 <;>
        simp [cut, mid, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
    rw [show CopyWidth.word.guard = guardCopyWord from rfl, done]
    exact ⟨rfl, keep _ (by decide), keep _ (by decide), keep _ (by decide),
      mid6, rfl, keep⟩
  · have eq (r : Addr) :
        Crypto.RISCV64.Branch.eq.taken r 0#64 = decide (r.toNat < 1) := by
      have e : r.toNat < 1 ↔ r = 0#64 := by
        constructor
        · intro h
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, Nat.zero_mod]
          omega
        · intro h
          simp [h]
      by_cases zero : r = 0#64 <;> simp [Crypto.RISCV64.Branch.taken, e, zero]
    have done : execute [guardCopyByte] s =
        {s with pc := s.pc + if (leftInChunk s).toNat < 1 then -68#64 else 4#64} := by
      change (if Crypto.RISCV64.Branch.eq.taken (leftInChunk s) (s.reg 0#5)
        then {s with pc := s.pc + -68#64} else s.advance 4) = _
      rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, eq]
      by_cases cut : (leftInChunk s).toNat < 1 <;> simp [cut, Crypto.RISCV64.CPU.advance]
    rw [show CopyWidth.byte.guard = [guardCopyByte] from rfl, done]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

def runCopy (w : CopyWidth) : Nat → CPU → CPU
  | 0, s => execute w.guard s
  | n + 1, s => runCopy w n (execute w.copy (execute w.guard s))

structure CopyEntry (w : CopyWidth) (n extra : Nat) (s : CPU) : Prop where
  remaining : (leftInChunk s).toNat = w.bytes * n + extra
  finalRemainder : extra < w.bytes
  sourceSeparate : ∀ i < w.bytes * n, ∀ j < w.bytes * n, atByte (source s) i ≠ atByte (target s) j
  scratchSeparate : ∀ i < w.bytes * n, ∀ j < w.bytes * n, atByte (scratch s) i ≠ atByte (target s) j

structure CopyResult (w : CopyWidth) (n extra : Nat) (s t : CPU) : Prop where
  writes : XorWrites (source s) (scratch s) (target s) (w.bytes * n) s.mem t.mem
  nextSource : source t = atByte (source s) (w.bytes * n)
  nextTarget : target t = atByte (target s) (w.bytes * n)
  nextScratch : scratch t = atByte (scratch s) (w.bytes * n)
  rest : (leftInChunk t).toNat = extra
  pc : t.pc = s.pc + w.exitDistance
  preserves : ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 28#5 → r ≠ 29#5 →
    t.reg r = s.reg r

private theorem separate_distance (p b : Addr) (n : Nat) (h : ∀ j < n, p ≠ atByte b j) :
    n ≤ (p - b).toNat := by
  by_contra! smaller
  exact h _ smaller (address_reconstruct b p).symm

attribute [local irreducible] execute

set_option maxHeartbeats 6500000 in
theorem copy_loop (w : CopyWidth) (n extra : Nat) (s : CPU) (entry : CopyEntry w n extra s) :
    CopyResult w n extra s (runCopy w n s) := by
  induction n generalizing s with
  | zero =>
    let t := execute w.guard s
    have g := copy_guard w s
    change t.mem = _ ∧ source t = _ ∧ _ at g
    have last : (leftInChunk s).toNat < w.bytes := by
      simpa only [entry.remaining, Nat.mul_zero, Nat.zero_add] using entry.finalRemainder
    rw [runCopy]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change XorWrites (source s) (scratch s) (target s) (w.bytes * 0) s.mem t.mem
      simp [XorWrites, g.1]
    · simpa [atByte] using g.2.1
    · simpa [atByte] using g.2.2.1
    · simpa [atByte] using g.2.2.2.1
    · simpa [g.2.2.2.2.1] using entry.remaining
    · exact g.2.2.2.2.2.1.trans (by rw [if_pos last])
    · exact fun r h _ _ _ _ _ _ => g.2.2.2.2.2.2 r h
  | succ n ih =>
    let guarded := execute w.guard s
    let mid := execute w.copy guarded
    have g := copy_guard w s
    change guarded.mem = _ ∧ source guarded = _ ∧ _ at g
    have step := copy_step w guarded
    change mid.mem = _ ∧ source mid = _ ∧ _ at step
    have src : source mid = atByte (source s) w.bytes := by rw [step.2.1, g.2.1]; rfl
    have dst : target mid = atByte (target s) w.bytes := by rw [step.2.2.1, g.2.2.1]; rfl
    have ks : scratch mid = atByte (scratch s) w.bytes := by rw [step.2.2.2.1, g.2.2.2.1]; rfl
    have size := entry.remaining
    rw [Nat.mul_succ] at size
    have countBound : w.bytes < 2^64 := by cases w <;> decide
    have left : (leftInChunk mid).toNat = w.bytes * n + extra := by
      rw [step.2.2.2.2.1, g.2.2.2.2.1, BitVec.toNat_sub, size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound]
      have bound := (leftInChunk s).isLt
      rw [size] at bound
      have sum : 2 ^ 64 - w.bytes + (w.bytes * n + w.bytes + extra) =
          w.bytes * n + extra + 2 ^ 64 := by omega
      rw [sum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have next : CopyEntry w n extra mid := by
      refine ⟨left, entry.finalRemainder, ?_, ?_⟩
      · intro i hi j hj
        rw [src, dst, atByte_add, atByte_add]
        apply entry.sourceSeparate <;> rw [Nat.mul_succ] <;> omega
      · intro i hi j hj
        rw [ks, dst, atByte_add, atByte_add]
        apply entry.scratchSeparate <;> rw [Nat.mul_succ] <;> omega
    have tail := ih mid next
    have before := transferred_bytes w guarded
    change XorWrites (source guarded) (scratch guarded) (target guarded) w.bytes guarded.mem mid.mem at before
    rw [g.1, g.2.1, g.2.2.1, g.2.2.2.1] at before
    have later := tail.writes
    rw [src, dst, ks] at later
    have width := (leftInChunk s).isLt
    rw [size] at width
    have joined := before.append later (by omega)
      (fun i hi => separate_distance _ _ _ fun j hj => entry.sourceSeparate _
        (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega))
      (fun i hi => separate_distance _ _ _ fun j hj => entry.scratchSeparate _
        (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega))
    rw [runCopy]
    refine ⟨?_, ?_, ?_, ?_, tail.rest, ?_, ?_⟩
    · simpa only [Nat.mul_succ, Nat.add_comm w.bytes] using joined
    · rw [tail.nextSource, src, atByte_add, Nat.mul_succ, Nat.add_comm w.bytes]
    · rw [tail.nextTarget, dst, atByte_add, Nat.mul_succ, Nat.add_comm w.bytes]
    · rw [tail.nextScratch, ks, atByte_add, Nat.mul_succ, Nat.add_comm w.bytes]
    · rw [tail.pc, step.2.2.2.2.2.1, g.2.2.2.2.2.1, if_neg (by omega)]
      cases w <;> simp [CopyWidth.copyDistance, CopyWidth.exitDistance, BitVec.add_assoc]
    · intro r h5 h6 h7 h20 h21 h28 h29
      exact ((tail.preserves r h5 h6 h7 h20 h21 h28 h29).trans
        (step.2.2.2.2.2.2 r h6 h7 h20 h21 h28 h29)).trans (g.2.2.2.2.2.2 r h5)

end Crypto.ChaCha20.RISCV64
