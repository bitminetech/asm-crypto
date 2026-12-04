import Proofs.X25519.RISCV64InverseCall

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.X25519.Invert.RISCV64 (Op fullStack resultRegion)
open Crypto.X25519Cswap (maskWord fieldRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Mul (RepresentsProduct)

def finalMask : Op := .core (.core (.core (.core (.sub 9 0 20))))

theorem final_mask_bytes : decodeAt 404 = some finalMask := by decide +kernel

theorem final_mask (s : CPU) (last : Bool) (bit : s.reg 20 = BitVec.ofNat 64 last.toNat) :
    finalMask.step s = (s.advance 4).put 9 (maskWord last) := by
  change (s.advance 4).put 9 (0#64 - s.reg 20) = _
  rw [bit]
  cases last <;> rfl

theorem run_final_swaps {base : Addr} {s : CPU} (last : Bool) (pc : s.pc = base + 404#64)
    (bit : s.reg 20 = BitVec.ofNat 64 last.toNat) (even : base.toNat % 2 = 0)
    (stack : (⟨s.reg 2, 512⟩ : Region).Valid) :
    ∃ out, SwapPair base 20 21 last (finalMask.step s) out ∧
      fieldImage out = (fieldImage s).swap last ∧ out.pc = base + 428#64 ∧
      out.reg 2 = s.reg 2 ∧ out.reg 18 = s.reg 18 := by
  let marked := finalMask.step s
  have effect : marked = _ := final_mask s last bit
  have pos : marked.pc = base + BitVec.ofNat 64 (prepareOffset 20) := by
    rw [effect]
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have sameStack : marked.reg 2 = s.reg 2 := by
    rw [effect]
    simp (config := {decide := true}) [reg_put, reg_advance]
  have valid : (⟨marked.reg 2, 512⟩ : Region).Valid := by rwa [sameStack]
  have mask : marked.reg 9 = maskWord last := by
    rw [effect]
    simp (config := {decide := true}) [reg_put]
  obtain ⟨out, pair⟩ := swap_pair 20 21 last rfl rfl rfl pos even valid mask
  refine ⟨out, pair, ?_, ?_, (pair.saved 2 (by simp [holdsWorkRegister])).trans sameStack, ?_⟩
  · rw [pair.values]
    unfold fieldImage
    rw [sameStack]
    have mem : marked.mem = s.mem := by rw [effect]; rfl
    rw [mem]
  · rw [pair.ret, BitVec.add_assoc]
    rfl
  · rw [pair.saved 18 (by simp [holdsWorkRegister]), effect]
    simp (config := {decide := true}) [reg_put, reg_advance]

theorem InverseCall.keeps_x2 {base : Addr} {s out : CPU} (call : InverseCall base s out)
    (pc : s.pc = base + 428#64) (area : InverseArea s) :
    fieldImage out .x2 = fieldImage s .x2 := by
  let whole := inverseArea (s.reg 2)
  let target := regionSlice whole 720 32
  let keep := regionSlice whole 304 32
  have effect := call_effect base inverseSite s pc
  have input := effect.arguments 0 .temp (by rfl)
  change (called inverseSite s).reg 10#5 = s.reg 2 + 480#64 at input
  have stack : fullStack (called inverseSite s) = regionSlice whole 0 240 := by
    unfold fullStack Crypto.HMACSHA256.stackRegion
    rw [show (called inverseSite s).reg 2#5 = _ from effect.stack]
    unfold whole regionSlice inverseArea
    simp
  have result : resultRegion (called inverseSite s) = target := by
    unfold resultRegion target whole regionSlice inverseArea
    rw [input]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have source : keep.base = s.reg 2 + BitVec.ofNat 64 Slot.x2.offset := by
    unfold keep whole regionSlice inverseArea
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have keepValid : keep.Valid := regionSlice_valid _ _ _ area.valid (by change 336 ≤ 752; decide)
  have same (j : Nat) (fit : j < 32) :
      out.mem.cells (s.reg 2 + BitVec.ofNat 64 (Slot.x2.offset + j)) =
        s.mem.cells (s.reg 2 + BitVec.ofNat 64 (Slot.x2.offset + j)) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← source, ← effect.memory]
    have inside := caller_region_contains_offset _ keepValid j fit
    apply call.native.outside
    · rw [stack]
      exact fun hit => regionSlices_disjoint whole 0 240 304 32 area.valid (by decide)
        (by change 336 ≤ 752; decide) _ ⟨hit, inside⟩
    · rw [result]
      exact fun hit => regionSlices_disjoint whole 304 32 720 32 area.valid (by decide)
        (by change 752 ≤ 752; decide) _ ⟨inside, hit⟩
  unfold fieldImage
  rw [call.stack]
  exact congrArg Crypto.X25519.Add.Words.bytes (ARM64.slotWords_of_cells _ _ _ .x2 same)

def finalMulSite : Fin 24 := 23

theorem final_product {base : Addr} {s inverted : CPU} (inverse : InverseCall base s inverted)
    (pc : s.pc = base + 428#64) (even : base.toNat % 2 = 0) (area : InverseArea s) :
    let out := executeWork finalMulSite (.mul .temp .x2 .temp) inverted
    WorkResult base finalMulSite (.mul .temp .x2 .temp) inverted out ∧
      RepresentsProduct (fieldImage s .x2) (fieldImage inverted .temp) (fieldImage out .temp) := by
  have entered : inverted.pc = base + BitVec.ofNat 64 (prepareOffset finalMulSite) := inverse.pc
  have ran := work_result (call_effect base finalMulSite inverted entered) (job := .mul .temp .x2 .temp) rfl even
  refine ⟨ran, ?_⟩
  rw [← inverse.keeps_x2 pc area]
  exact ran.value

end Crypto.X25519.Ladder.RISCV64
