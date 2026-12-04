import Proofs.BlsG2Neg.RISCV64Prefix
import Proofs.BlsG2Neg.CopyMemory

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion copiedMemory)
open Crypto.BlsG1Neg.RISCV64 (frameBase frameMemory)
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256.ARM64 (writeWords)

def source (s : CPU) : Addr := s.reg 11#5
def destination (s : CPU) : Addr := s.reg 10#5

def writeCoordinate (m : Arm64.Memory) (src dst : Addr) :=
  writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 12

theorem entered_regs (s : CPU) :
    (entered s).reg 9#5 = destination s ∧ (entered s).reg 18#5 = source s ∧
    (entered s).reg 2#5 = frameBase s := by
  simp (config := {decide := true}) [entered, source, destination, CPU.reg, CPU.put]

theorem first_copy_regs (s : CPU) :
    (firstCopy s).reg 9#5 = destination s ∧ (firstCopy s).reg 18#5 = source s ∧
    (firstCopy s).reg 2#5 = frameBase s := by
  change (copyRun .x (entered s)).reg 9#5 = _ ∧
    (copyRun .x (entered s)).reg 18#5 = _ ∧ (copyRun .x (entered s)).reg 2#5 = _
  rw [copy_keeps _ _ _ (by decide +kernel), copy_keeps _ _ _ (by decide +kernel),
    copy_keeps _ _ _ (by decide +kernel)]
  exact entered_regs s

private theorem second_copy_regs (s : CPU) :
    (secondCopy s).reg 9#5 = destination s ∧ (secondCopy s).reg 18#5 = source s ∧
    (secondCopy s).reg 2#5 = frameBase s := by
  change (copyRun .z (firstCopy s)).reg 9#5 = _ ∧
    (copyRun .z (firstCopy s)).reg 18#5 = _ ∧ (copyRun .z (firstCopy s)).reg 2#5 = _
  rw [copy_keeps _ _ _ (by decide +kernel), copy_keeps _ _ _ (by decide +kernel),
    copy_keeps _ _ _ (by decide +kernel)]
  exact first_copy_regs s

theorem prepared_registers (s : CPU) :
    (prepared s).reg 10#5 = destination s + 96#64 ∧
      (prepared s).reg 11#5 = source s + 96#64 ∧ (prepared s).reg 2#5 = frameBase s := by
  obtain ⟨dst, src, sp⟩ := second_copy_regs s
  have put (t : CPU) :
      let r := {((t.put 10#5 (t.reg 9#5 + 96#64)).put 11#5 (t.reg 18#5 + 96#64)) with pc := t.pc + 8#64}
      r.reg 10#5 = t.reg 9#5 + 96#64 ∧ r.reg 11#5 = t.reg 18#5 + 96#64 ∧ r.reg 2#5 = t.reg 2#5 := by
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  exact ⟨(put _).1.trans (congrArg (· + 96#64) dst),
    (put _).2.1.trans (congrArg (· + 96#64) src), (put _).2.2.trans sp⟩

theorem prepared_pc (s : CPU) : (prepared s).pc = s.pc + 92#64 := by
  change (secondCopy s).pc + 8#64 = _
  have x : (firstCopy s).pc = s.pc + 56#64 := by
    change (copyRun .x (entered s)).pc = _
    rw [(copy_outcome .x (entered s)).1]
    change s.pc + 32#64 + 6#64 + 18#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have z : (secondCopy s).pc = s.pc + 84#64 := by
    change (copyRun .z (firstCopy s)).pc = _
    rw [(copy_outcome .z (firstCopy s)).1, x]
    change s.pc + 56#64 + 10#64 + 18#64 = _
    simp only [BitVec.add_assoc]
    rfl
  rw [z, BitVec.add_assoc]
  rfl

theorem first_copy_memory (s : CPU)
    (srcX : (copyRegion (source s) 12).Valid) (dstX : (copyRegion (destination s) 12).Valid)
    (separateX : source s = destination s ∨ (copyRegion (source s) 12).Disjoint (copyRegion (destination s) 12)) :
    (firstCopy s).mem = writeCoordinate (frameMemory s) (source s) (destination s) := by
  obtain ⟨dx, sx, _⟩ := entered_regs s
  change (copyRun .x (entered s)).mem = _
  rw [(copy_outcome .x (entered s)).2, sx, dx]
  change copiedMemory 12 (frameMemory s) (source s + 0#64) (destination s + 0#64) = _
  simp only [BitVec.add_zero, writeCoordinate]
  exact copied_words_memory_of_alias 12 _ _ _ srcX dstX separateX

private theorem argument_mem (s : CPU) :
    ({((s.put 10#5 (s.reg 9#5 + 96#64)).put 11#5 (s.reg 18#5 + 96#64)) with
      pc := s.pc + 8#64} : CPU).mem = s.mem := rfl

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute in
set_option maxRecDepth 8192 in
theorem prepared_memory (s : CPU)
    (srcX : (copyRegion (source s) 12).Valid) (dstX : (copyRegion (destination s) 12).Valid)
    (srcZ : (copyRegion (source s + 192#64) 12).Valid) (dstZ : (copyRegion (destination s + 192#64) 12).Valid)
    (separateX : source s = destination s ∨ (copyRegion (source s) 12).Disjoint (copyRegion (destination s) 12))
    (separateZ : source s + 192#64 = destination s + 192#64 ∨ (copyRegion (source s + 192#64) 12).Disjoint (copyRegion (destination s + 192#64) 12)) :
    (prepared s).mem =
      writeCoordinate (writeCoordinate (frameMemory s) (source s) (destination s))
        (source s + 192#64) (destination s + 192#64) := by
  obtain ⟨dz, sz, _⟩ := first_copy_regs s
  have initial : (prepared s).mem = (secondCopy s).mem := argument_mem (secondCopy s)
  have final : (secondCopy s).mem = copiedMemory 12 (firstCopy s).mem
      (source s + 192#64) (destination s + 192#64) := by
    change (copyRun .z (firstCopy s)).mem = _
    rw [(copy_outcome .z (firstCopy s)).2, sz, dz]
    rfl
  exact initial.trans (final.trans (by
    rw [first_copy_memory s srcX dstX separateX]
    exact copied_words_memory_of_alias 12 _ _ _ srcZ dstZ separateZ))

end Crypto.BlsG2Neg.RISCV64
