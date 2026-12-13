import Proofs.BlsFp2MulStandard.ARMSerialPrep
import Proofs.BlsFp2Mul.ARMClaim
import Proofs.BlsFp2Mul.ARMEpilogue

namespace Crypto.BlsFp2MulStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word writeWords_canRead read64_eq_of_cells)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open Crypto.BlsFp2Mul.ARM64 (enterFrame entered exitFrame allocated frameBytes savedAddress savedValue
  restored epilogue restored_control restored_register saved_abi untouchedMask wordRegion ReadWords readWords workRegion values)

def clearStatus : List Arm64.Instr := [move .x0 .xzr]

set_option maxRecDepth 18000 in
theorem clear_effect (s : Arm64.State) :
    let out := runDecoded clearStatus s
    out.readReg64 .x0 = 0 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [clearStatus, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.xzr, Arm64.Reg.lr,
    Crypto.ARM64.Imported.trace_read_write_reg64]

private theorem exitKeepsStatus : exitFrame.all (preservesRegisters (fun n => decide (n = 0))) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 38000000 in
theorem exact_entry_result_exit :
    code = (((prepare ++ storesOutput) ++ clearStatus) ++ exitFrame) := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem untouched (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame untouchedMask s (runDecoded code s) := by
  apply decoded_register_frame
  decide +kernel

structure Result {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  answer : values out.mem (result c.cpu).base =
    ethlibReference (encoded c.cpu.mem (left c.cpu).base) (encoded c.cpu.mem (right c.cpu).base)
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  status : out.readReg64 .x0 = 0
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬ (result c.cpu).Contains p →
    ¬ (stackRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem full_serial {base : Address} (c : Invocation base) : Result c (runDecoded code c.cpu) := by
  let ready := initialTerms c.cpu
  let written := runDecoded storesOutput ready
  let cleared := runDecoded clearStatus written
  let out := runDecoded exitFrame cleared
  have prepared := before_outputs c
  let a0 := pack (readWords c.cpu.mem (left c.cpu).base 6)
  let a1 := pack (readWords c.cpu.mem ((left c.cpu).base + 48#64) 6)
  let b0 := pack (readWords c.cpu.mem (right c.cpu).base 6)
  let b1 := pack (readWords c.cpu.mem ((right c.cpu).base + 48#64) 6)
  obtain ⟨outputs⟩ := compute_outputs ready prepared.loans a0 a1 b0 b1 prepared.first prepared.second prepared.cross
    c.leftLow c.leftHigh c.rightLow c.rightHigh
  have destination : ready.readReg64 .x2 = c.cpu.readReg64 .x2 := prepared.output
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
  obtain ⟨zero, clearedMem, clearedSP, clearedStatus, clearedLink⟩ := clear_effect written
  have clearedMem : cleared.mem = written.mem := clearedMem
  have clearedSP : cleared.sp = written.sp := clearedSP
  have exit : out = restored cleared := epilogue cleared ((clearedSP.trans sp) ▸ c.stackAlignment)
    (by rw [clearedMem, clearedSP]; exact saveReadable)
  obtain ⟨restPC, restSP, restStatus, restMem⟩ := restored_control cleared
  have exactRun : runDecoded code c.cpu = out := by
    rw [exact_entry_result_exit, run_append, run_append, run_append]
    rfl
  have recovered (i : Nat) (hi : i < 10) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (19+i))) = savedValue c.cpu i := by
    rw [exit, restored_register _ i hi, clearedSP, sp, clearedMem]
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
  have finalMem : out.mem = written.mem := (exit ▸ restMem).trans clearedMem
  have finalSP : out.sp = c.cpu.sp := by
    rw [exit, restSP, clearedSP, sp, allocated, frameBytes]
    exact BitVec.sub_add_cancel _ _
  have held : Crypto.AES128CTR.ARM64.RegisterFrame untouchedMask c.cpu out := exactRun ▸ untouched c.cpu
  rw [exactRun]
  refine ⟨?_, ?_, ?_, ?_, saved_abi _ _ held recovered finalSP, ?_⟩
  · rw [ethlib_agreement _ _ (by simpa only [encoded, decode_coefficient] using c.leftLow)
      (by simpa only [encoded, decode_coefficient] using c.leftHigh)
      (by simpa only [encoded, decode_coefficient] using c.rightLow)
      (by simpa only [encoded, decode_coefficient] using c.rightHigh),
      values, finalMem, reference_from_products _ _ _ c.leftLow c.leftHigh c.rightLow c.rightHigh]
    exact Prod.ext (by simpa only [result, wordRegion, destination] using outputs.realValue)
      (by simpa only [result, wordRegion, destination] using outputs.imaginaryValue)
  · exact (exit ▸ restPC).trans (clearedLink.trans ret)
  · exact (exit ▸ restStatus).trans (clearedStatus.trans live)
  · exact ((decoded_register_frame (fun n => decide (n = 0)) exitFrame cleared exitKeepsStatus).regs 0 rfl).trans zero
  · intro p _ awayResult awayStack
    rw [finalMem, outside p awayResult]
    exact prepared.outside p awayStack

theorem Result.canonical {base : Address} {c : Invocation base} {out : Arm64.State}
    (facts : Result c out) :
    (values out.mem (result c.cpu).base).1 < Crypto.BlsFpNeg.modulus ∧
    (values out.mem (result c.cpu).base).2 < Crypto.BlsFpNeg.modulus := by
  rw [facts.answer]
  exact canonical_ethlib _ _

theorem Result.decoded {base : Address} {c : Invocation base} {out : Arm64.State}
    (facts : Result c out) :
    Crypto.BlsFp2MulFpStandard.decode (values out.mem (result c.cpu).base) =
      multiplyDecoded (Crypto.BlsFp2MulFpStandard.decode (values c.cpu.mem (left c.cpu).base))
        (Crypto.BlsFp2MulFpStandard.decode (values c.cpu.mem (right c.cpu).base)) := by
  rw [facts.answer]
  simpa only [encoded, values, decode_coefficient] using
    decoded_ethlib (encoded c.cpu.mem (left c.cpu).base) (encoded c.cpu.mem (right c.cpu).base)
      (by simpa only [encoded, decode_coefficient] using c.leftLow)
      (by simpa only [encoded, decode_coefficient] using c.leftHigh)
      (by simpa only [encoded, decode_coefficient] using c.rightLow)
      (by simpa only [encoded, decode_coefficient] using c.rightHigh)

#print axioms full_serial

end Crypto.BlsFp2MulStandard.ARM64
