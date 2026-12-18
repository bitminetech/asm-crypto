import Proofs.BlsMillerAdd.RISCVCode
import Proofs.HMACSHA256.RISCV64Frame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Reg Addr reg_put reg_advance reg_zero memory_put memory_advance)
open Crypto.Poly1305.RISCV64 (execute scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlot aligned_link)

private theorem clear_effect (s : CPU) :
    (scalar (.addi 10 0 0) 2).step s = (s.advance 2).put 10 0 := by
  change (s.advance 2).put 10 (s.reg 0 + 0#64) = _
  rw [reg_zero]
  rfl

private theorem load_effect (s : CPU) (r : Reg) (off : Addr) :
    (scalar (.load .double r 2 off) 4).step s =
      (s.advance 4).put r (s.mem.read64 (s.reg 2#5 + off)) := rfl

private theorem stack_release (s : CPU) :
    (scalar (.addi 2 2 720) 4).step s = (s.advance 4).put 2 (s.reg 2 + 720#64) := rfl

private theorem return_link (s : CPU) :
    (scalar .ret 2).step s = {s with pc := s.reg 1 &&& ~~~1#64} := rfl

private theorem release_effect (s : CPU) :
    let restored := (((((((s.put 10 0).put 1 (s.mem.read64 (s.reg 2#5 + 672#64))).put 9 (s.mem.read64 (s.reg 2#5 + 680#64))).put 18 (s.mem.read64 (s.reg 2#5 + 688#64))).put 19 (s.mem.read64 (s.reg 2#5 + 696#64))).put 20 (s.mem.read64 (s.reg 2#5 + 704#64))).put 21 (s.mem.read64 (s.reg 2#5 + 712#64)))
    execute release s = {restored.put 2 (s.reg 2#5 + 720#64) with
      pc := s.mem.read64 (s.reg 2#5 + 672#64) &&& ~~~1#64} := by
  simp (config := {decide := true}) only [release, execute, List.foldl_cons, List.foldl_nil,
    clear_effect, load_effect, stack_release, return_link, reg_put, reg_advance, memory_advance, memory_put,
    if_true, if_false]
  rfl

structure Returned (entry before out : CPU) : Prop where
  status : out.reg 10 = 0
  link : out.pc = entry.reg 1#5
  stack : out.reg 2#5 = entry.reg 2#5
  preserved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register
  memory : out.mem = before.mem

theorem return_effect (entry s : CPU)
    (stack : s.reg 2#5 = (locations entry).work)
    (aligned : (entry.reg 1#5).toNat % 2 = 0)
    (words : ∀ i : Fin 6, s.mem.read64 (entry.reg 2#5 - 48#64 + BitVec.ofNat 64 (8 * i.val)) =
      entry.reg (saved i.val))
    (stable : ∀ i : Fin 13, i.val = 1 ∨ 7 ≤ i.val →
      s.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register) :
    Returned entry s (execute release s) := by
  have base : s.reg 2#5 + 672#64 = entry.reg 2#5 - 48#64 := by
    rw [stack]
    change entry.reg 2 - 720#64 + 672#64 = entry.reg 2#5 - 48#64
    bv_omega
  have r0 : s.mem.read64 (s.reg 2#5 + 672#64) = entry.reg 1 := by
    have w := words 0
    rw [← base, BitVec.add_assoc] at w
    exact w
  have r1 : s.mem.read64 (s.reg 2#5 + 680#64) = entry.reg 9 := by
    have w := words 1
    rw [← base, BitVec.add_assoc] at w
    exact w
  have r2 : s.mem.read64 (s.reg 2#5 + 688#64) = entry.reg 18 := by
    have w := words 2
    rw [← base, BitVec.add_assoc] at w
    exact w
  have r3 : s.mem.read64 (s.reg 2#5 + 696#64) = entry.reg 19 := by
    have w := words 3
    rw [← base, BitVec.add_assoc] at w
    exact w
  have r4 : s.mem.read64 (s.reg 2#5 + 704#64) = entry.reg 20 := by
    have w := words 4
    rw [← base, BitVec.add_assoc] at w
    exact w
  have r5 : s.mem.read64 (s.reg 2#5 + 712#64) = entry.reg 21 := by
    have w := words 5
    rw [← base, BitVec.add_assoc] at w
    exact w
  rw [release_effect, r0, r1, r2, r3, r4, r5]
  let restored := ((((((((s.put 10 0).put 1 (entry.reg 1)).put 9 (entry.reg 9)).put 18 (entry.reg 18)).put 19 (entry.reg 19)).put 20 (entry.reg 20)).put 21 (entry.reg 21)).put 2 (s.reg 2#5 + 720#64))
  have read (r : Reg) :
      ({restored with pc := entry.reg 1 &&& ~~~1#64} : CPU).reg r = restored.reg r := rfl
  refine ⟨?_, aligned_link _ aligned, ?_, ?_, rfl⟩
  · change restored.reg 10 = 0
    simp [restored, reg_put]
  · change restored.reg 2#5 = _
    simp [restored, reg_put, stack, locations, BitVec.sub_add_cancel]
  · intro i
    rw [read]
    obtain ⟨i, hi⟩ := i
    interval_cases i
    · change restored.reg 1#5 = entry.reg 1#5
      simp [restored, reg_put]
    · change restored.reg 8#5 = entry.reg 8#5
      simp [restored, reg_put]
      exact stable 1 (by decide)
    · change restored.reg 9#5 = entry.reg 9#5
      simp [restored, reg_put]
    · change restored.reg 18#5 = entry.reg 18#5
      simp [restored, reg_put]
    · change restored.reg 19#5 = entry.reg 19#5
      simp [restored, reg_put]
    · change restored.reg 20#5 = entry.reg 20#5
      simp [restored, reg_put]
    · change restored.reg 21#5 = entry.reg 21#5
      simp [restored, reg_put]
    · change restored.reg 22#5 = entry.reg 22#5
      simp [restored, reg_put]
      exact stable 7 (by decide)
    · change restored.reg 23#5 = entry.reg 23#5
      simp [restored, reg_put]
      exact stable 8 (by decide)
    · change restored.reg 24#5 = entry.reg 24#5
      simp [restored, reg_put]
      exact stable 9 (by decide)
    · change restored.reg 25#5 = entry.reg 25#5
      simp [restored, reg_put]
      exact stable 10 (by decide)
    · change restored.reg 26#5 = entry.reg 26#5
      simp [restored, reg_put]
      exact stable 11 (by decide)
    · change restored.reg 27#5 = entry.reg 27#5
      simp [restored, reg_put]
      exact stable 12 (by decide)

#print axioms return_effect

end Crypto.BlsMillerAdd.RISCV64
