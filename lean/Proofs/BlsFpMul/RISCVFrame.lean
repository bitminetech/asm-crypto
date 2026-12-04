import Proofs.BlsFpMul.RISCVSerial
import Proofs.KzgFrMul.RISCVFrame

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.BlsFpNeg (Words)
open Crypto.Kzg.FrMul.RISCV64 (savedStack savedMemory saveRegs stackRegion saved_words read_outside_stack)

private def savedValue (reg : Reg → Addr) (slot : Nat) : Addr := reg (saveRegs[slot]?.getD 0)

def resultRegion (s : CPU) : Region := ⟨s.reg 10, 48⟩
def leftRegion (s : CPU) : Region := ⟨s.reg 11, 48⟩
def rightRegion (s : CPU) : Region := ⟨s.reg 12, 48⟩
def constantRegion (s : CPU) : Region := ⟨poolAddress s, 56⟩

structure Footprints (s : CPU) : Prop where
  stack : (stackRegion s).Valid
  result : (resultRegion s).Valid
  left : (leftRegion s).Valid
  right : (rightRegion s).Valid
  constants : (constantRegion s).Valid
  resultSeparate : (stackRegion s).Disjoint (resultRegion s)
  leftSeparate : (stackRegion s).Disjoint (leftRegion s)
  rightSeparate : (stackRegion s).Disjoint (rightRegion s)
  constantsSeparate : (stackRegion s).Disjoint (constantRegion s)
  leftAlias : (resultRegion s).base = (leftRegion s).base ∨ (resultRegion s).Disjoint (leftRegion s)
  rightAlias : (resultRegion s).base = (rightRegion s).base ∨ (resultRegion s).Disjoint (rightRegion s)

theorem load_limbs_outside (s : CPU) (stack : (stackRegion s).Valid) (target : Region)
    (known : target.Valid) (separate : (stackRegion s).Disjoint target) (extent : 48 ≤ target.bytes) :
    readLimbs (savedMemory s) target.base = readLimbs s.mem target.base := by
  have a := read_outside_stack s stack target known separate 0 (by omega)
  have b := read_outside_stack s stack target known separate 8 (by omega)
  have c := read_outside_stack s stack target known separate 16 (by omega)
  have d := read_outside_stack s stack target known separate 24 (by omega)
  have low : (savedMemory s).read64 target.base = s.mem.read64 target.base := by simpa using a
  have e := read_outside_stack s stack target known separate 32 (by omega)
  have f := read_outside_stack s stack target known separate 40 (by omega)
  unfold readLimbs
  rw [low, b, c, d, e, f]

theorem restore_saved (s out : CPU) (answer : Words) (regions : Footprints s) (actual : SerialResult s out answer)
    (slot : Reg × Nat) (member : slot ∈ saveRegs.zipIdx) : out.reg slot.1 = s.reg slot.1 := by
  rw [actual.restored slot member]
  have slotBound : slot.2 < 9 := by
    have checked : ∀ x ∈ saveRegs.zipIdx, x.2 < 9 := by decide +kernel
    exact checked slot member
  have value : savedValue s.reg slot.2 = s.reg slot.1 := by
    have same : ∀ x ∈ saveRegs.zipIdx, saveRegs[x.2]?.getD 0 = x.1 := by decide +kernel
    exact congrArg s.reg (same slot member)
  have stable : out.mem.read64 (savedStack s + BitVec.ofNat 64 (8 * slot.2)) =
      (savedMemory s).read64 (savedStack s + BitVec.ofNat 64 (8 * slot.2)) := by
    apply read64_eq_of_cells
    intro i
    rw [actual.memory, writeLimbs]
    apply writeWords_outside
    apply caller_outside_delta (resultRegion s) regions.result
    intro result
    apply regions.resultSeparate _ ⟨?_, result⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (stackRegion s) regions.stack _ (by
      change 8 * slot.2 + i.val < 80
      have := i.isLt
      omega)
  rw [stable, saved_words, writeWords_word _ _ _ _ _ slotBound (by decide)]
  exact value

end Crypto.BlsFpMul.RISCV64
