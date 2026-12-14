import Proofs.Secp256k1ModPow.ARMFinishGrants
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.Secp256k1.ModPow.ARM64
open Crypto.P256.ModPow (referenceValue encodeMont)

open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion_aligned readGrant_slice)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_canRead writeWords_word)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs WriteBlock)

namespace Invocation

variable {base : Word} (c : Invocation base)

private theorem copyBaseAddress : c.loopEnd.sp + 96#64 = (saveArea c.cpu).base := by
  rw [c.loop_stack, frame_base, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem resultWritable : WriteBlock c.loopEnd.mem (c.loopEnd.readReg64 .x19) := by
  rw [c.loop_dest]
  have grant (off : Nat) (fit : off + 8 ≤ 32) : c.loopEnd.mem.canWrite (c.cpu.readReg64 .x3 + BitVec.ofNat 64 off) 8 = true := by
    have original := caller_region_write _ _ c.outputValid c.outputWrite off 8 fit
    rw [canWrite_cells_eq c.loopEnd.mem c.cpu.mem]
    · exact original
    · intro i bound
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have contained := caller_region_contains_offset _ c.outputValid (off + i) (by change off + i < 32; omega)
      exact c.before_output_frame _ (fun hit => c.stackOutput _ ⟨hit, contained⟩)
  have first := grant 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  exact ⟨first, grant 8 (by decide), grant 16 (by decide), grant 24 (by decide)⟩

theorem restoreReadable (i : Fin 12) :
    c.loopEnd.mem.canRead (c.loopEnd.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [c.copyBaseAddress]
  have fits : 8 * i.val + 8 ≤ (saveArea c.cpu).bytes := by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega
  have read := caller_region_read _ _ c.saveValid
    (readGrant_slice _ _ 96 96 c.stackValid (by change 192 ≤ 192; exact Nat.le_refl _) c.stackRead) _ _ fits
  rw [canRead_cells_eq c.loopEnd.mem (frameMem c.cpu 96#64)]
  · exact writeWords_canRead _ _ _ _ _ _ read
  · intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.save_frame _ (caller_region_contains_offset _ c.saveValid (8 * i.val + j) (by change 8 * i.val + j < 96; omega))

theorem resultMemory : outputMemory c.loopEnd =
    writeLimbs c.loopEnd.mem (c.cpu.readReg64 .x3) (readLimbs c.loopEnd.mem (c.loopEnd.sp + 32#64)) := by
  rw [outputMemory, c.loop_dest]

private theorem frame_word (s : Arm64.State) (i : Fin 12) :
    (frameMem s 96#64).read64 ((saveArea s).base + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  rw [frame_base, frameMem]
  exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

private theorem saved_word_after_store (s : Arm64.State) (mem : Arm64.Memory) (w : Crypto.P256.ModAdd.Words)
    (validDst : (destination s).Valid) (validSaved : (saveArea s).Valid)
    (separate : (saveArea s).Disjoint (destination s))
    (same : ∀ p, (saveArea s).Contains p → mem.cells p = (frameMem s 96#64).cells p)
    (i : Fin 12) :
    (writeLimbs mem (destination s).base w).read64 ((saveArea s).base + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem s 96#64).read64 ((saveArea s).base + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let p := (saveArea s).base + BitVec.ofNat 64 (8 * i.val + j.val)
  have inside : (saveArea s).Contains p := caller_region_contains_offset _ validSaved _ (by
    change 8 * i.val + j.val < 96
    have := i.isLt
    have := j.isLt
    omega)
  have away : ¬(destination s).Contains p := fun hit => separate p ⟨inside, hit⟩
  exact (cells_preserved mem (destination s) w p (by change 32 ≤ 32; exact Nat.le_refl _)
    validDst away).trans (same p inside)

theorem saved_value (i : Fin 12) :
    (outputMemory c.loopEnd).read64 (c.loopEnd.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  let atSaved := (saveArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)
  have savedSeparate : (saveArea c.cpu).Disjoint (destination c.cpu) :=
    fun p ⟨held, external⟩ => c.stackOutput p ⟨c.save_inside held, external⟩
  have value : (writeLimbs c.loopEnd.mem (destination c.cpu).base
      (readLimbs c.loopEnd.mem (c.loopEnd.sp + 32#64))).read64 atSaved = c.cpu.readReg64 (savedRegister i.val) :=
    (saved_word_after_store c.cpu c.loopEnd.mem _ c.outputValid c.saveValid savedSeparate c.save_frame i).trans
      (frame_word c.cpu i)
  have output : (outputMemory c.loopEnd).read64 atSaved = c.cpu.readReg64 (savedRegister i.val) :=
    (congrArg (fun mem : Arm64.Memory => mem.read64 atSaved) c.resultMemory).trans value
  have address := congrArg (fun p => p + BitVec.ofNat 64 (8 * i.val)) c.copyBaseAddress
  exact (congrArg (outputMemory c.loopEnd).read64 address).trans output

def returned : Arm64.State := runDecoded leave c.loopEnd

theorem restoreAligned : (c.loopEnd.sp + 96#64) &&& 15#64 = 0#64 := by
  have h := stackRegion_aligned c.cpu.sp 96 c.stackAlignment (by decide) (by have := c.stackSize; omega)
  have aligned : (c.loopEnd.sp + 96#64) &&& 15#64 = 0#64 := by
    rw [c.copyBaseAddress, frame_base]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h
  exact aligned

theorem exit_effect : Left c.loopEnd c.returned :=
  leave_effect c.loopEnd c.loop_result.ready.accReads c.resultWritable c.restoreAligned c.restoreReadable

end Invocation

end Crypto.Secp256k1.ModPow.ARM64
