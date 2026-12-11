import Proofs.KzgFrMul.RISCVSerial
import Proofs.HMACSHA256.RISCV64Scheduling

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)

def stackRegion (s : CPU) : Region := ⟨savedStack s, 80⟩
def resultRegion (s : CPU) : Region := ⟨s.reg 12, 32⟩
def leftRegion (s : CPU) : Region := ⟨s.reg 10, 32⟩
def rightRegion (s : CPU) : Region := ⟨s.reg 11, 32⟩
def constantRegion (s : CPU) : Region := ⟨poolAddress s, 40⟩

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

private def saveValue (reg : Reg → Addr) (slot : Nat) : Addr := reg (saveRegs[slot]?.getD 0)

private theorem save_layout (m : Memory) (base : Addr) (reg : Reg → Addr) :
    saveRegs.zipIdx.foldl (fun mem (r,i) => mem.write64 (base + BitVec.ofNat 64 (8 * i)) (reg r)) m =
      writeWords m base (saveValue reg) 9 := rfl

theorem saved_words (s : CPU) : savedMemory s = writeWords s.mem (savedStack s) (saveValue s.reg) 9 :=
  save_layout s.mem (savedStack s) s.reg

theorem save_outside (s : CPU) (region : (stackRegion s).Valid) (p : Addr) (outside : ¬(stackRegion s).Contains p) :
    (savedMemory s).cells p = s.mem.cells p := by
  have past : 80 ≤ (p - savedStack s).toNat := caller_outside_delta _ region p outside
  rw [saved_words]
  exact writeWords_outside _ _ _ _ _ (by omega)

theorem read_outside_stack (s : CPU) (stack : (stackRegion s).Valid) (target : Region)
    (known : target.Valid) (separate : (stackRegion s).Disjoint target) (off : Nat)
    (fits : off + 8 ≤ target.bytes) :
    (savedMemory s).read64 (target.base + BitVec.ofNat 64 off) = s.mem.read64 (target.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply save_outside s stack
  intro inside
  apply separate _ ⟨inside, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset target known _ (by have := i.isLt; omega)

theorem load_limbs_outside (s : CPU) (stack : (stackRegion s).Valid) (target : Region)
    (known : target.Valid) (separate : (stackRegion s).Disjoint target) (extent : 32 ≤ target.bytes) :
    readLimbs (savedMemory s) target.base = readLimbs s.mem target.base := by
  have a := read_outside_stack s stack target known separate 0 (by omega)
  have b := read_outside_stack s stack target known separate 8 (by omega)
  have c := read_outside_stack s stack target known separate 16 (by omega)
  have d := read_outside_stack s stack target known separate 24 (by omega)
  have low : (savedMemory s).read64 target.base = s.mem.read64 target.base := by simpa using a
  unfold readLimbs
  rw [low, b, c, d]

theorem restore_saved (s out : CPU) (answer : Words) (regions : Footprints s) (actual : SerialResult s out answer)
    (slot : Reg × Nat) (member : slot ∈ saveRegs.zipIdx) (kept : slot.1 ≠ 8) : out.reg slot.1 = s.reg slot.1 := by
  rw [actual.restored slot member kept]
  have slotBound : slot.2 < 9 := by
    have checked : ∀ x ∈ saveRegs.zipIdx, x.2 < 9 := by decide +kernel
    exact checked slot member
  have value : saveValue s.reg slot.2 = s.reg slot.1 := by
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
  rw [stable, saved_words, writeWords_word _ _ _ _ _ slotBound (by decide), value]

end Crypto.Kzg.FrMul.RISCV64
