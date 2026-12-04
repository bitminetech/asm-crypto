import Proofs.AES128GHASH.X86.BodyBinding
import Proofs.AES128GHASH.X86.Latch

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def cycle (s : Cpu) : Cpu := execute latch (run bodyInstructions s)

def multiply (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => cycle (multiply s n)

private theorem body_counter (s : Cpu) (live : s.ms = none) :
    (run bodyInstructions s).regs.get .rbx = s.regs.get .rbx := by
  rw [(run_effect bodyInstructions s live).1]
  simp (config := {decide := true}) [bodyInstructions, runRegs, BodyInstruction.onRegisters,
    Regs.get_set_ne]

private theorem truncate_small (x : Val) (small : x.toNat < 2 ^ 32) : Value.trunc .d x = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Value.trunc, BitVec.toNat_and]
  change x.toNat &&& (2 ^ 32 - 1) = x.toNat
  exact Nat.and_two_pow_sub_one_of_lt_two_pow small

private theorem dword_ofNat (n : Nat) (fit : n < 2 ^ 32) :
    Value.trunc .d (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply truncate_small
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fit

private theorem next_count_ofNat (s : Cpu) (n : Nat) (pos : 0 < n) (bound : n ≤ 128)
    (rounds : s.regs.get .rbx = BitVec.ofNat 64 n) : nextCount s = BitVec.ofNat 64 (n - 1) := by
  unfold nextCount Flags.subResult
  rw [rounds, dword_ofNat n (by omega)]
  change Value.trunc .d (BitVec.ofNat 64 n - BitVec.ofNat 64 1) = _
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega), dword_ofNat _ (by omega)]

private theorem count_zero_ofNat (n : Nat) (fit : n ≤ 128) :
    Value.isZero .d (BitVec.ofNat 64 n) = decide (n = 0) := by
  unfold Value.isZero
  rw [dword_ofNat n (by omega)]
  by_cases zero : n = 0
  · subst n; rfl
  · have notZero : BitVec.ofNat 64 n ≠ (0 : Val) := by
      intro h
      have value := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at value
      exact zero ((Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)).symm.trans value)
    simp only [zero, decide_false, beq_eq_false_iff_ne.mpr notZero]

attribute [local irreducible] run execute

set_option maxRecDepth 8192 in
theorem cycle_effect (s : Cpu) (live : s.ms = none) (pc : canonical s.rip = true)
    (n : Nat) (positive : 0 < n) (small : n ≤ 128) (counter : s.regs.get .rbx = BitVec.ofNat 64 n) :
    let out := cycle s
    values out.regs = AES128GHASH.step (values s.regs) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = (if n = 1 then s.rip + 70#64 else s.rip) ∧
    out.regs.get .rbx = BitVec.ofNat 64 (n - 1) := by
  let mid := run bodyInstructions s
  obtain ⟨value, mem, running, moved⟩ := body_effect s live
  have target : mid.rip - 66#64 = s.rip := by
    rw [show mid.rip = _ from moved, BitVec.add_sub_cancel]
  obtain ⟨next, left, finalMem, finalLive, regs⟩ := latch_effect mid running (by rwa [target])
  have counted : nextCount mid = BitVec.ofNat 64 (n - 1) :=
    next_count_ofNat mid n positive small ((body_counter s live).trans counter)
  have outputs : values (execute latch mid).regs = values mid.regs := by
    unfold values
    rw [regs .r8 (by decide), regs .r9 (by decide), regs .r12 (by decide), regs .r13 (by decide),
      regs .r14 (by decide), regs .r15 (by decide)]
  refine ⟨outputs.trans value, finalMem.trans mem, finalLive, ?_, ?_⟩
  · change (execute latch mid).rip = _
    rw [next, counted, count_zero_ofNat _ (by omega), target]
    have exits : n - 1 = 0 ↔ n = 1 := by omega
    have stepped : mid.rip + 4#64 = s.rip + 70#64 := by
      rw [show mid.rip = _ from moved, BitVec.add_assoc]
      rfl
    rw [stepped]
    simp [exits]
  · change (execute latch mid).regs.get .rbx = _
    rw [left, counted, dword_ofNat _ (by omega)]

attribute [local irreducible] cycle

set_option maxRecDepth 8192 in
theorem multiply_effect (s : Cpu) (live : s.ms = none) (pc : canonical s.rip = true)
    (counter : s.regs.get .rbx = 128#64)
    (blank : (values s.regs).sum = ⟨0, 0⟩) (n : Nat) (fit : n ≤ 128) :
    let out := multiply s n
    values out.regs = AES128GHASH.run (values s.regs).input (values s.regs).factor n ∧
    out.mem = s.mem ∧ out.ms = none ∧
    out.rip = (if n = 128 then s.rip + 70#64 else s.rip) ∧ out.regs.get .rbx = BitVec.ofNat 64 (128 - n) := by
  induction n with
  | zero =>
    refine ⟨?_, rfl, live, ?_, counter⟩
    · simp only [multiply, AES128GHASH.run, ← blank]
    · simp [multiply]
  | succ n ih =>
    let mid := multiply s n
    obtain ⟨step, mem, running, next, remaining⟩ := ih (by omega)
    have aligned : mid.rip = s.rip := by simpa [show n ≠ 128 by omega] using next
    obtain ⟨value, stays, finalLive, moved, left⟩ :=
      cycle_effect mid running (by rwa [aligned]) (128 - n) (by omega) (by omega) remaining
    refine ⟨?_, stays.trans mem, finalLive, ?_, ?_⟩
    · exact value.trans (congrArg AES128GHASH.step step)
    · change (cycle mid).rip = _
      have exits : 128 - n = 1 ↔ n + 1 = 128 := by omega
      rw [moved, aligned]
      simp only [exits]
    · change (cycle mid).regs.get .rbx = _
      rw [left, show 128 - n - 1 = 128 - (n + 1) by omega]

theorem multiply_product (s : Cpu) (live : s.ms = none) (pc : canonical s.rip = true)
    (counter : s.regs.get .rbx = 128#64) (blank : (values s.regs).sum = ⟨0, 0⟩) :
    (values (multiply s 128).regs).sum.pack =
      mul (values s.regs).input.pack (values s.regs).factor.pack := by
  have progress := (multiply_effect s live pc counter blank 128 (by decide)).1
  rw [progress, full_product]

#print axioms multiply_product
end AES128GHASH.X86_64
