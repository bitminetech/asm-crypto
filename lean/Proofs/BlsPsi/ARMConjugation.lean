import Proofs.BlsPsi.ARMCoordinateInputs
import Proofs.BlsPsi.ARMMultiplierSetup

namespace Crypto.BlsPsi.ARM64
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords fieldRegion)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.BlsPsi2.ARM64 (PlatformFrame platform_of_x18 keepX18)

def coordinateNegEntry (y : Bool) (s : State) := negEntered y (realCopied y s)

def coordinateConjugated (y : Bool) (s : State) := negated (coordinateNegEntry y s)

private theorem neg_sequence_pc {base : Address} {s : State} {y : Bool}
    (start : s.pc = base+BitVec.ofNat 64 (realSite y)) (copy : CoordinateCopy y s (realCopied y s)) :
    (realCopied y s).pc = base+BitVec.ofNat 64 (realSite y+32) := by
  rw [copy.pc,start,BitVec.add_assoc,BitVec.ofNat_add]

private theorem neg_sequence_lr {base : Address} {s : State} {y : Bool}
    (pc : s.pc = base+BitVec.ofNat 64 (realSite y+32)) :
    (negEntered y s).readReg64 .lr = base+BitVec.ofNat 64 (mulArgsSite y) := by
  unfold negEntered
  rw [entered_return,(neg_arguments s y).1.pc,pc,BitVec.add_assoc,BitVec.add_assoc]
  cases y <;> rfl

theorem coordinate_neg_ready {base : Address} (c : Invocation base) {y : Bool} {s : State} {past}
    (prior : LinkedExecution (imageAt base) c.cpu past s) (start : CoordinateStart c y s)
    (valid : BlsFp6Mul.reduced (readCoordinate s.mem (s.sp+coordinateOffset y))) :
    NegEntry base (coordinateNegEntry y s) := by
  have access := real_copy_access c prior start.stack y
  have copy := real_effect access
  have pc := neg_sequence_pc start.pc copy
  have copied := real_copy_linked start.pc start.live (prior.keeps_code (c.loaded .wrapper)) access
  have high : fieldRegion (s.sp+coordinateOffset y+48#64) = coefficientArea c.cpu y true := by
    rw [start.stack,imaginary_operand_shape]
  have low : copiedRegion (s.sp+192#64) 6 = temporaryReal c.cpu := by rw [start.stack,destination_shape]
  have preserved : ∀ p, constantMember base p → (realCopied y s).mem.cells p = c.cpu.mem.cells p := by
    intro p member
    have outFrame : ¬(frame c.cpu).Contains p := fun own => c.noConstantWrite p (.inr own) member
    rw [copy.mem]
    exact (copied_outside _ _ _ _ access.output p (fun h => outFrame (scratch_inside c (real_inside c (low ▸ h))))).trans
      (start.outside p outFrame)
  have imag := imaginary_kept access (high.symm ▸ coefficient_valid c y true)
    (high.symm ▸ low.symm ▸ real_disjoint c y true)
  apply neg_ready c (prior.append copied) pc (copy.active.trans start.live) (copy.sp.trans start.stack) _ (neg_pool_match c preserved)
  rw [copy.sp,imag]
  have value := valid.2
  rw [coefficient_value] at value
  rw [BitVec.add_assoc]
  simpa only [BitVec.add_assoc] using value

structure Conjugated {base : Address} (c : Invocation base) (y : Bool) (s t : State) : Prop where
  pc : t.pc = base+BitVec.ofNat 64 (mulArgsSite y)
  stack : t.sp = s.sp
  live : t.status = .Running
  x19 : t.readReg64 .x19 = s.readReg64 .x19
  x20 : t.readReg64 .x20 = s.readReg64 .x20
  x21 : t.readReg64 .x21 = s.readReg64 .x21
  x22 : t.readReg64 .x22 = s.readReg64 .x22
  platform : PlatformFrame s t
  result : readCoordinate t.mem (s.sp+192#64) =
    conjugate (readCoordinate s.mem (s.sp+coordinateOffset y))
  outside : ∀ p, ¬(mulTemporary c.cpu).Contains p → t.mem.cells p = s.mem.cells p

private def keepNegPrep (r : Nat) : Bool := r == 18 || r == 19 || r == 20 || r == 21 || r == 22

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem coordinate_conjugated {base : Address} (c : Invocation base) {y : Bool} {s : State}
    (start : CoordinateStart c y s) (access : RealCopyAccess y s)
    (ready : NegEntry base (coordinateNegEntry y s)) :
    Conjugated c y s (coordinateConjugated y s) := by
  let copied := realCopied y s
  let e := coordinateNegEntry y s
  let out := negated e
  have cop := real_effect access
  have prep : NegPointers y copied e := neg_pointers copied y
  have result : NegEffect e out := neg_effect ready
  have high : fieldRegion (s.sp+coordinateOffset y+48#64) = coefficientArea c.cpu y true := by
    rw [start.stack,imaginary_operand_shape]
  have low : copiedRegion (s.sp+192#64) 6 = temporaryReal c.cpu := by rw [start.stack,destination_shape]
  have dst : fieldRegion (e.readReg64 .x1) = temporaryImaginary c.cpu := by
    rw [prep.output,cop.sp,start.stack,imaginary_shape]
    rfl
  have src : e.readReg64 .x0 = s.sp+coordinateOffset y+48#64 := by rw [prep.input,cop.sp]
  have imag := imaginary_kept access (high.symm ▸ coefficient_valid c y true)
    (high.symm ▸ low.symm ▸ real_disjoint c y true)
  have realPart := negate_preserves_real ready (dst.symm ▸ imaginary_valid c) access.output
    ((show fieldRegion (s.sp+192#64) = temporaryReal c.cpu from low).symm ▸ dst.symm ▸ real_imaginary_disjoint c)
  have arithmetic : readCoordinate out.mem (s.sp+192#64) =
      conjugate (readCoordinate s.mem (s.sp+coordinateOffset y)) := by
    unfold conjugate
    rw [coefficient_value,coefficient_value,realPart,prep.mem,real_copy_value access,BitVec.add_assoc]
    have i : (readWords out.mem (e.readReg64 .x1)).value =
        BlsPsi2.coefficientNeg (readWords e.mem (e.readReg64 .x0)).value := neg_value ready
    rw [prep.output,cop.sp,prep.mem,src,imag] at i
    exact Prod.ext rfl (by simpa only [BitVec.add_assoc] using i)
  have preservePrep := Crypto.AES128CTR.ARM64.decoded_register_frame keepNegPrep (negArgs y) copied
    (by cases y <;> decide +kernel)
  have throughReg (r : BitVec 5) (a : keepNegPrep r.toNat = true)
      (b : Crypto.AES128CTR.ARM64.nativeSaved r.toNat = true) (link : Reg.gpr r ≠ .lr) :
      out.readReg64 (.gpr r) = copied.readReg64 (.gpr r) :=
    (result.abi.regs r b).trans ((entered_register (negSite y) (negReady y copied) (.gpr r) link).trans
      (preservePrep.regs r a))
  have platform : PlatformFrame copied out :=
    platform_of_x18 (throughReg 18#5 (by decide) (by decide) (by decide))
      (result.abi.vectors.trans preservePrep.vectors) (result.abi.fpsr.trans preservePrep.fpsr)
      (result.abi.threadPointer.trans preservePrep.threadPointer)
  refine ⟨result.ret.trans (neg_sequence_lr (neg_sequence_pc start.pc cop)),
    result.stack.trans (prep.stack.trans cop.sp),result.live,
    (throughReg 19#5 (by decide) (by decide) (by decide)).trans cop.output,
    (throughReg 20#5 (by decide) (by decide) (by decide)).trans cop.input,
    (throughReg 21#5 (by decide) (by decide) (by decide)).trans cop.constant,
    (throughReg 22#5 (by decide) (by decide) (by decide)).trans cop.mask,
    cop.platform.trans platform,arithmetic,?_⟩
  intro p outOfTemp
  have lowShape : Crypto.HMACSHA256.regionSlice (mulTemporary c.cpu) 0 48 = temporaryReal c.cpu := by
    rw [mul_temp_shape,real_shape]
    simp [Crypto.HMACSHA256.regionSlice]
  have highShape : Crypto.HMACSHA256.regionSlice (mulTemporary c.cpu) 48 48 = temporaryImaginary c.cpu := by
    rw [mul_temp_shape,imaginary_shape]
    simp only [Crypto.HMACSHA256.regionSlice,BitVec.add_assoc]
    rfl
  have lowInside : (temporaryReal c.cpu).Contains p → (mulTemporary c.cpu).Contains p := by
    rw [← lowShape]
    exact Crypto.HMACSHA256.regionSlice_inside _ 0 48 (mul_temp_valid c)
      (by change 0+48 ≤ 96; decide) p
  have highInside : (temporaryImaginary c.cpu).Contains p → (mulTemporary c.cpu).Contains p := by
    rw [← highShape]
    exact Crypto.HMACSHA256.regionSlice_inside _ 48 48 (mul_temp_valid c)
      (by change 48+48 ≤ 96; decide) p
  have now : ¬(fieldRegion (e.readReg64 .x1)).Contains p := fun h => outOfTemp (highInside (dst ▸ h))
  have first : ¬(copiedRegion (s.sp+192#64) 6).Contains p := fun h => outOfTemp (lowInside (low ▸ h))
  change out.mem.cells p = s.mem.cells p
  rw [result.memory]
  have unchanged := Crypto.HMACSHA256.ARM64.writeWords_outside e.mem (e.readReg64 .x1)
    (BlsFpNeg.ARM64.nthWord (BlsFpNeg.negateWords (readWords e.mem (e.readReg64 .x0)))) 6 p
    (caller_outside_delta _ (dst.symm ▸ imaginary_valid c) p now)
  exact unchanged.trans ((congrArg (fun m => m.cells p) prep.mem).trans
    ((congrArg (fun m => m.cells p) cop.mem).trans (copied_outside _ _ _ _ access.output p first)))

private theorem conjugation_prepare {base : Address} {c : Invocation base} {y : Bool} {s : State}
    {past} (prior : LinkedExecution (imageAt base) c.cpu past s) (start : CoordinateStart c y s) :
    LinkedExecution (imageAt base) s
      (realEvents y s.pc s.sp ++
        (negSetupEvents (base+BitVec.ofNat 64 (realSite y+32)) s.sp ++ [dispatchEvent base s.sp (negSite y)]))
      (coordinateNegEntry y s) := by
  have access := real_copy_access c prior start.stack y
  have copy := real_effect access
  have copied := real_copy_linked start.pc start.live (prior.keeps_code (c.loaded .wrapper)) access
  have pc := neg_sequence_pc start.pc copy
  have call := neg_entered pc (copy.active.trans start.live)
    (copied.keeps_code (prior.keeps_code (c.loaded .wrapper)))
  rw [pc,copy.sp] at call
  exact copied.append call

theorem conjugation_paired {base : Address} {c d : Invocation base} {s t : State} {y : Bool}
    {past} (priorL : LinkedExecution (imageAt base) c.cpu past s)
    (priorR : LinkedExecution (imageAt base) d.cpu past t)
    (same : SamePublic c.cpu d.cpu)
    (left : CoordinateStart c y s) (right : CoordinateStart d y t)
    (validL : BlsFp6Mul.reduced (readCoordinate s.mem (s.sp+coordinateOffset y)))
    (validR : BlsFp6Mul.reduced (readCoordinate t.mem (t.sp+coordinateOffset y))) :
    ∃ events, events.length ≤ 48 ∧
      LinkedExecution (imageAt base) s events (coordinateConjugated y s) ∧
      LinkedExecution (imageAt base) t events (coordinateConjugated y t) ∧
      Conjugated c y s (coordinateConjugated y s) ∧ Conjugated d y t (coordinateConjugated y t) := by
  have l := coordinate_neg_ready c priorL left validL
  have r := coordinate_neg_ready d priorR right validR
  have stack : s.sp = t.sp := by rw [left.stack,right.stack,same.sp]
  have pc : s.pc = t.pc := left.pc.trans right.pc.symm
  have copyL := real_effect (real_copy_access c priorL left.stack y)
  have copyR := real_effect (real_copy_access d priorR right.stack y)
  have pointersL := neg_pointers (realCopied y s) y
  have pointersR := neg_pointers (realCopied y t) y
  have childStack : (coordinateNegEntry y s).sp = (coordinateNegEntry y t).sp := by
    change (negEntered y (realCopied y s)).sp = (negEntered y (realCopied y t)).sp
    rw [pointersL.stack,pointersR.stack,copyL.sp,copyR.sp,stack]
  have sharedRegisters : Crypto.AES128CTR.ARM64.PublicRegisters (Neg.publicArgs false)
      (coordinateNegEntry y s) (coordinateNegEntry y t) := by
    refine ⟨l.pc.trans r.pc.symm,childStack,?_⟩
    intro i listed
    simp [Neg.publicArgs, Crypto.BlsFpNeg.ARM64.StandardTrace.publicArgsFor] at listed
    rcases listed with rfl | rfl | rfl
    · change (negEntered y (realCopied y s)).readReg64 .x0 = (negEntered y (realCopied y t)).readReg64 .x0
      rw [pointersL.input,pointersR.input,copyL.sp,copyR.sp,stack]
    · change (negEntered y (realCopied y s)).readReg64 .x1 = (negEntered y (realCopied y t)).readReg64 .x1
      rw [pointersL.output,pointersR.output,copyL.sp,copyR.sp,stack]
    · change (negEntered y (realCopied y s)).readReg64 .lr = (negEntered y (realCopied y t)).readReg64 .lr
      rw [neg_sequence_lr (neg_sequence_pc left.pc copyL),neg_sequence_lr (neg_sequence_pc right.pc copyR)]
  obtain ⟨events,length,runL,runR⟩ := neg_paired l r sharedRegisters
  have prepL := conjugation_prepare priorL left
  have prepR := conjugation_prepare priorR right
  rw [← pc,← stack] at prepR
  have len : (realEvents y s.pc s.sp ++
      (negSetupEvents (base+BitVec.ofNat 64 (realSite y+32)) s.sp ++ [dispatchEvent base s.sp (negSite y)])).length = 11 := rfl
  refine ⟨_,?_,prepL.append runL,prepR.append runR,coordinate_conjugated c left
    (real_copy_access c priorL left.stack y) l,coordinate_conjugated d right
    (real_copy_access d priorR right.stack y) r⟩
  rw [List.length_append,len,length]
  decide

end Crypto.BlsPsi.ARM64
