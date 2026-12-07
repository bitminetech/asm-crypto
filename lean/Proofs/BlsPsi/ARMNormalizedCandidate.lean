import Proofs.BlsPsi.ARMNormalizeTrace
import Proofs.BlsPsi.ARMThroughCoordinates

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg.ARM64 (fieldRegion readWords)
open Crypto.BlsFp2Mul (read_field_agree read_field_written)
open Crypto.BlsPsi2 (readCoordinate readState coordinateArea)
open Crypto.BlsPsi2.ARM64 (PlatformFrame platform_of_x18)

theorem normalize_access {base : Address} (c : Invocation base) {s : State} {past}
    (run : LinkedExecution (imageAt base) c.cpu past s) (stack : s.sp = c.cpu.sp-384#64) :
    NormalizeAccess base s := by
  have low : copiedRegion (s.sp+192#64) 6 = temporaryReal c.cpu := by rw [stack,destination_shape]
  have high : copiedRegion (s.sp+240#64) 6 = temporaryImaginary c.cpu := by rw [stack,imaginary_shape]; rfl
  have fit (i : Fin 6) : Nat.mul 8 (Fin.val i)+8 ≤ 48 := by fin_cases i <;> decide +kernel
  refine ⟨low.symm ▸ real_valid c,high.symm ▸ imaginary_valid c,c.oneValid,?_,?_,?_,?_,?_⟩
  · rw [low]
    exact fun p pair => c.noConstantWrite p (.inr (scratch_inside c (real_inside c pair.1))) (.inr (.inl pair.2))
  · rw [low,high]
    exact real_imaginary_disjoint c
  · intro i
    exact caller_region_read _ _ c.oneValid (fun p h => keeps_read run p 1 (c.readConstants p (.inr (.inl h)))) _ _ (fit i)
  · intro i
    exact caller_region_write _ _ (low.symm ▸ real_valid c) (fun p h =>
      keeps_write run p 1 (c.writeStack p (scratch_inside c (real_inside c (low ▸ h))))) _ _ (fit i)
  · intro i
    exact caller_region_write _ _ (high.symm ▸ imaginary_valid c) (fun p h =>
      keeps_write run p 1 (c.writeStack p (scratch_inside c (imaginary_inside c (high ▸ h))))) _ _ (fit i)

structure CandidateReady {base : Address} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = base+316#64
  stack : s.sp = c.cpu.sp-384#64
  live : s.status = .Running
  input : s.readReg64 .x20 = c.cpu.readReg64 .x0
  output : s.readReg64 .x19 = c.cpu.readReg64 .x1
  finiteMask : s.readReg64 .x22 = BlsPsi2.finiteMask (!(BlsPsi2.atInfinity (originalPoint c.cpu)))
  platform : PlatformFrame c.cpu s
  candidate : readState s.mem s.sp =
    (candidateTarget false (originalPoint c.cpu),candidateTarget true (originalPoint c.cpu),(BlsPsi2.montgomeryOne,0))
  outside : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → s.mem.cells p = (captured c.cpu).mem.cells p

private def keepNorm (r : Nat) : Bool := r == 18 || r == 19 || r == 20 || r == 22

private theorem field_outside (m : Arm64.Memory) (dst : Address) (w : BlsFpNeg.Words) (p : Address)
    (valid : (fieldRegion dst).Valid) (outside : ¬(fieldRegion dst).Contains p) :
    (BlsFpNeg.ARM64.writeWords m dst w).cells p = m.cells p :=
  Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 _ (caller_outside_delta _ valid _ outside)

set_option maxHeartbeats 2500000 in
private theorem normalize_preserves {base : Address} {s : State} (pc : s.pc = base+264#64)
    (access : NormalizeAccess base s) {p : Address}
    (noLow : ¬(fieldRegion (s.sp+192#64)).Contains p)
    (noHigh : ¬(fieldRegion (s.sp+240#64)).Contains p) : (normalized s).mem.cells p = s.mem.cells p := by
  rw [(normalize_effect pc access).memory]
  exact (field_outside _ _ _ _ access.upper noHigh).trans (field_outside _ _ _ _ access.lower noLow)

set_option maxRecDepth 15500 in
set_option maxHeartbeats 7000000 in
theorem candidate_ready {base : Address} {c : Invocation base} {s : State}
    (entry : ThroughCoordinates c s) (access : NormalizeAccess base s) : CandidateReady c (normalized s) := by
  have normalizedEffect := normalize_effect entry.pc access
  have regs : Crypto.AES128CTR.ARM64.RegisterFrame keepNorm s (normalized s) := by
    rw [← normalize_serial]
    exact Crypto.AES128CTR.ARM64.decoded_register_frame keepNorm normalizeCandidate s (by decide +kernel)
  have low : fieldRegion (s.sp+192#64) = temporaryReal c.cpu := by rw [entry.stack,real_shape]; rfl
  have high : fieldRegion (s.sp+240#64) = temporaryImaginary c.cpu := by rw [entry.stack,imaginary_shape]; rfl
  have platform : PlatformFrame s (normalized s) :=
    platform_of_x18 (regs.regs 18#5 (by decide)) regs.vectors regs.fpsr regs.threadPointer
  have untouched (p : Address) (byFrame : ¬(frame c.cpu).Contains p) :
      (normalized s).mem.cells p = s.mem.cells p :=
    normalize_preserves entry.pc access
      (fun h => byFrame (scratch_inside c (real_inside c (low ▸ h))))
      (fun h => byFrame (scratch_inside c (imaginary_inside c (high ▸ h))))
  have remains (y : Bool) :
      readCoordinate (normalized s).mem (s.sp+coordinateOffset y) = readCoordinate s.mem (s.sp+coordinateOffset y) := by
    have area := mul_result_shape c.cpu y
    rw [← entry.stack] at area
    change resultCoordinate c.cpu y = BlsFp6Neg.fp2Region (s.sp+coordinateOffset y) at area
    apply congrArg BlsFp2Add.Coefficients.values
    apply BlsFp6Neg.fp2_bytes_agree _ _ (area ▸ mul_result_valid c y)
    intro p included
    refine normalize_preserves entry.pc access ?_ ?_
    · intro k
      apply mul_result_temp_separate c y p
      refine ⟨area.symm ▸ included,?_⟩
      have slot : Crypto.HMACSHA256.regionSlice (mulTemporary c.cpu) 0 48 = temporaryReal c.cpu := by
        rw [mul_temp_shape,real_shape]; simp [Crypto.HMACSHA256.regionSlice]
      exact Crypto.HMACSHA256.regionSlice_inside _ 0 48 (mul_temp_valid c)
        (by change 0+48 ≤ 96; decide) p (slot.symm ▸ (low ▸ k))
    · intro k
      apply mul_result_temp_separate c y p
      refine ⟨area.symm ▸ included,?_⟩
      have slot : Crypto.HMACSHA256.regionSlice (mulTemporary c.cpu) 48 48 = temporaryImaginary c.cpu := by
        rw [mul_temp_shape,imaginary_shape]; simp only [Crypto.HMACSHA256.regionSlice,BitVec.add_assoc]; rfl
      exact Crypto.HMACSHA256.regionSlice_inside _ 48 48 (mul_temp_valid c)
        (by change 48+48 ≤ 96; decide) p (slot.symm ▸ (high ▸ k))
  have one : (readWords s.mem (oneArea base).base).value = BlsPsi2.montgomeryOne := by
    have agrees := read_field_agree _ c.oneValid (fun p inside => entry.outside p
      (fun h => c.noConstantWrite p (.inr h) (.inr (.inl inside))))
    exact (congrArg BlsFpNeg.Words.value agrees).trans c.oneValue
  have lower : readWords (normalized s).mem (s.sp+192#64) = readWords s.mem (oneArea base).base := by
    rw [normalizedEffect.memory]
    let lowerMem := BlsFpNeg.ARM64.writeWords s.mem (s.sp+192#64) (readWords s.mem (oneArea base).base)
    calc
      _ = readWords lowerMem (s.sp+192#64) := read_field_agree _ access.lower (fun p member =>
        field_outside lowerMem _ _ p access.upper (fun changed => access.adjacent p ⟨member,changed⟩))
      _ = _ := read_field_written _ _ _
  have upper : readWords (normalized s).mem (s.sp+240#64) = zeroWords := by
    rw [normalizedEffect.memory,read_field_written]
  have z : readCoordinate (normalized s).mem (s.sp+192#64) = (BlsPsi2.montgomeryOne,0) := by
    rw [coefficient_value,BitVec.add_assoc,show 192#64+48#64 = 240#64 from rfl,lower,upper,one]
    rfl
  refine ⟨normalizedEffect.pc,normalizedEffect.sp.trans entry.stack,normalizedEffect.live.trans entry.live,
    (regs.regs 20#5 (by decide)).trans entry.input,(regs.regs 19#5 (by decide)).trans entry.output,
    (regs.regs 22#5 (by decide)).trans entry.mask,entry.platform.trans platform,?_,?_,?_⟩
  · rw [normalizedEffect.sp]
    have x := remains false
    have y := remains true
    simp only [coordinateOffset,Bool.false_eq_true,if_false,if_true,BitVec.add_zero] at x y
    have c0 : (coordinateArea s.sp 0).base = s.sp := BitVec.add_zero _
    have c1 : (coordinateArea s.sp 1).base = s.sp+96#64 := rfl
    have c2 : (coordinateArea s.sp 2).base = s.sp+192#64 := rfl
    unfold readState
    rw [c0,c1,c2,x,y,z,entry.x,entry.y]
  · intro p away
    exact (untouched p away).trans (entry.outside p away)
  · intro p savedByte
    have space : (scratch c.cpu).Disjoint (saved c.cpu) :=
      Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1840+96 ≤ 1936; decide)
    exact (normalize_preserves entry.pc access (fun h => space p ⟨real_inside c (low ▸ h),savedByte⟩)
      (fun h => space p ⟨imaginary_inside c (high ▸ h),savedByte⟩)).trans (entry.savedFrame p savedByte)

end Crypto.BlsPsi.ARM64
