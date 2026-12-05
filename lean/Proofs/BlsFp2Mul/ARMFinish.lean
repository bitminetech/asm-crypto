import Proofs.BlsFp2Mul.ARMSerialPrep
import Proofs.BlsFp2Mul.ARMClaim
import Proofs.BlsFp2Mul.ARMEpilogue

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word writeWords_canRead read64_eq_of_cells)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

theorem exact_entry_result_exit :
    code = (prepare ++ storesOutput) ++ exitFrame := by
  rw [exact_program, storesOutput, imaginaryStageProgram]
  simp only [List.append_assoc]

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem full_serial {base : Address} (c : Invocation base) : Result c (runDecoded code c.cpu) := by
  let ready := initialTerms c.cpu
  let written := runDecoded storesOutput ready
  let out := runDecoded exitFrame written
  have prepared := before_outputs c
  let a0 := pack (readWords c.cpu.mem (left c.cpu).base 6)
  let a1 := pack (readWords c.cpu.mem ((left c.cpu).base + 48#64) 6)
  let b0 := pack (readWords c.cpu.mem (right c.cpu).base 6)
  let b1 := pack (readWords c.cpu.mem ((right c.cpu).base + 48#64) 6)
  obtain ⟨outputs⟩ := compute_outputs ready prepared.loans a0 a1 b0 b1 prepared.first prepared.second prepared.cross
    c.leftLow c.leftHigh c.rightLow c.rightHigh
  have destination : ready.readReg64 .x0 = c.cpu.readReg64 .x0 := prepared.output
  have mem : written.mem =
      writeWords (writeWords ready.mem ((result c.cpu).base + 48#64) outputs.earlier 6)
        (result c.cpu).base outputs.later 6 := by
    simpa only [result, wordRegion, destination] using outputs.memory
  have outside (p : Address) (away : ¬(result c.cpu).Contains p) : written.mem.cells p = ready.mem.cells p := by
    have low : (wordRegion (result c.cpu).base 6).Valid := by
      have h := c.resultValid
      change (result c.cpu).base.toNat + 96 ≤ 2^64 at h
      change (result c.cpu).base.toNat + 48 ≤ 2^64
      omega
    have higher : (wordRegion ((result c.cpu).base + 48#64) 6).Valid :=
      slice_valid (result c.cpu) 48 48 c.resultValid (by change _ ≤ 96; decide) (by decide)
    rw [mem]
    exact (writeWords_outside _ _ _ _ _
      (caller_outside_delta _ low _ (fun inLow => away (by
        change (result c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (result c.cpu).base.toNat + 96
        change (result c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (result c.cpu).base.toNat + 48 at inLow
        exact ⟨inLow.1, by have := inLow.2; omega⟩)))).trans
      (writeWords_outside _ _ _ _ _ (caller_outside_delta _ higher _ (fun inHigh =>
        away (slice_inside (result c.cpu) 48 48 c.resultValid (by change _ ≤ 96; decide) (by decide) _ inHigh))))
  have sp := outputs.stack.trans prepared.stack
  have ret := outputs.link.trans prepared.link
  have live := outputs.status.trans prepared.loans.running
  have saveUnchanged (p : Address) (saved : (savedRegion c.cpu).Contains p) :
      written.mem.cells p = (entered c.cpu).mem.cells p := by
    have notOutput : ¬(result c.cpu).Contains p := fun hit => c.stackOutput _ ⟨saved_in_stack c p saved, hit⟩
    apply (outside p notOutput).trans
    apply prepared.prologueFrame
    intro atWork
    refine slices_disjoint (stackRegion c.cpu) 0 288 288 80 c.stackValid (by decide)
        (by change _ ≤ 384; decide) (by decide) (by decide) p ⟨?_, saved⟩
    have stack : ready.sp = allocated c.cpu := prepared.stack
    change ready.sp.toNat ≤ p.toNat ∧ p.toNat < ready.sp.toNat + 288 at atWork
    rw [stack] at atWork
    simp only [slice, stackRegion, BitVec.add_zero]
    exact atWork
  have saveReadable : ReadWords written.mem (written.sp + 288#64) 10 := by
    have h : written.sp = allocated c.cpu := sp
    rw [h]
    apply region_read written.mem _ _ (saved_valid c)
    intro p saved
    have orig := c.readStack p (saved_in_stack c p saved)
    have left : written.mem.cells p = (entered c.cpu).mem.cells p := saveUnchanged p saved
    have held : (entered c.cpu).mem.canRead p 1 = true :=
      writeWords_canRead _ _ _ _ _ _ orig
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree, Arm64.Memory.perm, left] using held
  have exit : out = restored written := epilogue written (sp ▸ c.stackAlignment) saveReadable
  obtain ⟨restPC, restSP, restStatus, restMem⟩ := restored_control written
  have exactRun : runDecoded code c.cpu = out := by
    rw [exact_entry_result_exit, run_append, run_append]
    rfl
  have recovered (i : Nat) (hi : i < 10) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (19+i))) = savedValue c.cpu i := by
    rw [exit, restored_register _ i hi, sp]
    have load : written.mem.read64 (allocated c.cpu + BitVec.ofNat 64 (288 + 8*i)) =
        (entered c.cpu).mem.read64 (allocated c.cpu + BitVec.ofNat 64 (288 + 8*i)) := by
      apply read64_eq_of_cells
      intro k
      have ptr : allocated c.cpu + BitVec.ofNat 64 (288+8*i) + BitVec.ofNat 64 k.val =
          savedAddress c.cpu + BitVec.ofNat 64 (8*i + k.val) := by
        simp only [savedAddress, BitVec.ofNat_add, BitVec.add_assoc]
      rw [ptr]
      exact saveUnchanged _ (caller_region_contains_offset _ (saved_valid c) _ (by
        change 8*i + k.val < 80; have := k.isLt; omega))
    rw [load]
    change (writeWords c.cpu.mem (savedAddress c.cpu) (savedValue c.cpu) 10).read64
      (allocated c.cpu + BitVec.ofNat 64 (288 + 8*i)) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact writeWords_word _ _ _ _ _ hi (by decide)
  have finalMem : out.mem = written.mem := exit ▸ restMem
  have finalSP : out.sp = c.cpu.sp := by
    rw [exit, restSP, sp, allocated, frameBytes]
    exact BitVec.sub_add_cancel _ _
  have held : Crypto.AES128CTR.ARM64.RegisterFrame untouchedMask c.cpu out := exactRun ▸ untouched c.cpu
  rw [exactRun]
  refine ⟨?_, ?_, ?_, saved_abi _ _ held recovered finalSP, ?_⟩
  · rw [values, finalMem, reference_from_products _ _ _ c.leftLow c.leftHigh c.rightLow c.rightHigh]
    exact Prod.ext (by simpa only [result, wordRegion, destination] using outputs.realValue)
      (by simpa only [result, wordRegion, destination] using outputs.imaginaryValue)
  · exact (exit ▸ restPC).trans ret
  · exact (exit ▸ restStatus).trans live
  · intro p _ awayResult awayStack
    rw [finalMem, outside p awayResult]
    exact prepared.outside p awayStack

namespace bls_fp2_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := equal_of_serial (fun _ c => full_serial c)

#print axioms equal

end bls_fp2_mul
end Crypto.BlsFp2Mul.ARM64
