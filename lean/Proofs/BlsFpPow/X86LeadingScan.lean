import Proofs.BlsFpPow.X86Scan

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64.FieldReplay (loaded)

structure ScanResult {base : Val} (c : Invocation base) (s out : Cpu) (count : Nat) : Prop where
  frame : TableFrame c out
  pc : out.rip = base + (if rounds c.exponentWords.value count = 0 then 257#64 else 319#64)
  index : rounds c.exponentWords.value count ≠ 0 →
    out.regs.get .r12 = BitVec.ofNat 64 (rounds c.exponentWords.value count - 1)
  digit : rounds c.exponentWords.value count ≠ 0 →
    out.regs.get .rax = BitVec.ofNat 64 (digit c.exponentWords.value (rounds c.exponentWords.value count - 1))
  memory : out.mem = s.mem

theorem LatchSite.next_index (site : LatchSite) {s : Cpu} (i : Fin 96) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 6#64 + site.displacement) = true) (positive : 0 < i.val) :
    (execute site.code s).regs.get .r12 = BitVec.ofNat 64 (i.val - 1) := by
  rw [(latch_effect site s i live index target).count, index]
  calc
    BitVec.ofNat 64 i.val - 1#64 = BitVec.ofNat 64 (i.val - 1 + 1) - 1#64 := by
      rw [Nat.sub_add_cancel positive]
    _ = _ := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem scan_leading {base : Val} (c : Invocation base) (s : Cpu) (n : Nat) (bound : n < 96)
    (frame : TableFrame c s) (pc : s.rip = base + 224#64)
    (index : s.regs.get .r12 = BitVec.ofNat 64 n) (code : loaded x86Instructions base s) :
    ∃ out events, WrapperReplay base c.authority s events out ∧ ScanResult c s out (n + 1) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    let i : Fin 96 := ⟨n, bound⟩
    let e := c.exponentWords.value
    let inspected := DigitSite.scan.result s
    have target : canonical (s.rip + 27#64 + DigitSite.scan.displacement) = true := by
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      exact (c.wrapperRights.code 319 (by decide +kernel)).1
    obtain ⟨⟨_, examined⟩, nextPC, memory, live, digitRegister⟩ :=
      DigitSite.scan.replay c frame i index pc code target
    have ⟨inspectedFrame, stillIndex⟩ := DigitSite.scan.follow_frame c frame i index target
    by_cases zero : digit e n = 0
    · change digit c.exponentWords.value n = 0 at zero
      have atLatch : inspected.rip = base + BitVec.ofNat 64 251 := by
        simp only [DigitSite.taken, i, zero, bne_self_eq_false, pc, BitVec.add_assoc] at nextPC
        exact nextPC
      have latchTarget : canonical (inspected.rip + 6#64 + LatchSite.scan.displacement) = true := by
        rw [atLatch, BitVec.add_assoc, BitVec.add_assoc]
        exact (c.wrapperRights.code 224 (by decide +kernel)).1
      have latchIndex : inspected.regs.get .r12 = BitVec.ofNat 64 i.val := stillIndex.trans index
      let next := execute LatchSite.scan.code inspected
      have latch := latch_effect .scan inspected i live latchIndex latchTarget
      have nextFrame := LatchSite.scan.follow_frame c i inspectedFrame latchIndex latchTarget
      obtain ⟨_, changed⟩ := replay_fragment (latch_sites .scan) atLatch
        (examined.keeps_code c.wrapperRights code) c.wrapperRights (LatchSite.grants .scan c.authority inspected) latch.live
      have steps := examined.append changed
      have sameMemory := latch.memory.trans memory
      by_cases last : n = 0
      · subst n
        have done : rounds c.exponentWords.value (0 + 1) = 0 := by simp [rounds, zero]
        have leave : next.rip = base + 257#64 := by
          rw [latch.pc]
          simp only [LatchSite.taken, i, Fin.val_mk, Nat.lt_irrefl, decide_false, if_false, BitVec.add_zero,
            atLatch, BitVec.add_assoc]
          rfl
        exact ⟨next, _, steps, ⟨nextFrame, by simpa [done] using leave,
          fun needed => (needed done).elim, fun needed => (needed done).elim, sameMemory⟩⟩
      · have positive : 0 < n := by omega
        have again : next.rip = base + 224#64 := by
          rw [latch.pc]
          simp only [LatchSite.taken, i, Fin.val_mk, positive, decide_true, if_true, atLatch, BitVec.add_assoc]
          rfl
        have left : n - 1 < n := by omega
        have nextIndex := LatchSite.next_index .scan i live latchIndex latchTarget positive
        have equal : rounds e (n + 1) = rounds e (n - 1 + 1) := by
          rw [rounds, if_pos zero, Nat.sub_add_cancel positive]
        obtain ⟨out, _, found, result⟩ := ih (n - 1) left next (left.trans bound) nextFrame again nextIndex
          (steps.keeps_code c.wrapperRights code)
        refine ⟨out, _, steps.append found, ⟨result.frame, ?_, ?_, ?_, result.memory.trans sameMemory⟩⟩
        · change out.rip = base + (if rounds e (n + 1) = 0 then 257#64 else 319#64)
          rw [equal]
          exact result.pc
        · simpa [e, ← equal] using result.index
        · simpa [e, ← equal] using result.digit
    · change digit c.exponentWords.value n ≠ 0 at zero
      have nonzero : (digit c.exponentWords.value n != 0) = true := by simp [zero]
      have atFirst : inspected.rip = base + 319#64 := by
        rw [nextPC]
        simp only [DigitSite.taken, i, Fin.val_mk, nonzero, if_true, pc, BitVec.add_assoc, DigitSite.displacement]
        rfl
      have done : rounds c.exponentWords.value (n + 1) = n + 1 := by simp [rounds, zero]
      refine ⟨inspected, _, examined, ⟨inspectedFrame, ?_, ?_, ?_, memory⟩⟩
      · change inspected.rip = base + (if rounds e (n + 1) = 0 then 257#64 else 319#64)
        simpa [e, done] using atFirst
      · intro _
        change inspected.regs.get .r12 = BitVec.ofNat 64 (rounds e (n + 1) - 1)
        rw [done, Nat.add_sub_cancel]
        exact stillIndex.trans index
      · intro _
        change inspected.regs.get .rax = BitVec.ofNat 64 (digit e (rounds e (n + 1) - 1))
        rw [done, Nat.add_sub_cancel]
        exact digitRegister

end Crypto.BlsFpPow.X86_64
