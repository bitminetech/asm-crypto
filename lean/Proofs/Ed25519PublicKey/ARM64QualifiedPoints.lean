import Proofs.Ed25519PublicKey.ARM64QualifiedScope
import Proofs.Ed25519PointMul.ARM64Equal
import Proofs.Ed25519PointEncode.ARM64FPCR

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (stack_mask)
open PointEncode.ARM64 (encoderRegion powerRegion multiplyRegion freezeRegion exponentRegion)
open EthLib.Base.ByteOrder (toLE)

structure EncodeImage (base : Word) (s : State) : Prop where
  encoder : (PointEncode.ARM64.image (encodeBase base)).CodeLoaded s.mem
  power : (FePow.ARM64.powerProgram (powerRegion (encodeBase base)).base).CodeLoaded s.mem
  multiplier : (FeMul.ARM64.image (multiplyRegion (encodeBase base)).base).CodeLoaded s.mem
  freeze : (Freeze.ARM64.image (freezeRegion (encodeBase base)).base).CodeLoaded s.mem
  encoderFits : (encoderRegion (encodeBase base)).Valid
  powerFits : (powerRegion (encodeBase base)).Valid
  multiplierFits : (multiplyRegion (encodeBase base)).Valid
  freezeFits : (freezeRegion (encodeBase base)).Valid
  exponentFits : (exponentRegion (encodeBase base)).Valid
  literal : FePow.ARM64.fieldAt s (exponentRegion (encodeBase base)).base =
    toLE 32 (PointEncode.prime - 2)

def encodeInvocation {profile base s before entered}
    (layout : Layout profile base s) (args : EncodeArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (destination : before.readReg64 .x19 = s.readReg64 .x1)
    (image : EncodeImage base entered)
    (valid : PointEncode.WellFormed (PointEncode.ARM64.pointAt entered))
    (perms : ∀ p, (scope profile base s).protected p → entered.mem.perm p = s.mem.perm p)
    (lazy : ∀ p, (scope profile base s).shared p ∨ (frame s).Contains p →
      entered.mem.isLazyFree p = s.mem.isLazyFree p) :
    PointEncode.ARM64.Invocation (encodeBase base) := by
  have slots := encodeRegions args stack destination
  have stackSlot := slots.1
  have inputSlot := slots.2.1
  have outputSlot := slots.2.2
  have lower : (288#64 : Word).toNat ≤ s.sp.toNat :=
    Nat.le_trans (by decide : 288 ≤ 1504) layout.enough
  have sp : entered.sp.toNat = s.sp.toNat - 288 := by
    rw [args.stack, stack, BitVec.toNat_sub_of_le lower]
    rfl
  have spAlign : entered.sp.toNat % 16 = 0 := by
    rw [sp]
    have := layout.stackAligned
    omega
  have inFrame (p : Word) (hit : (PointEncode.ARM64.stackRegion entered).Contains p) : (frame s).Contains p := by
    rw [stackSlot] at hit
    exact sliceInside layout (by decide : 768 + 448 ≤ 1504) p hit
  have read (p : Word) (hit : (scope profile base s).shared p ∨ (frame s).Contains p) :
      entered.mem.canRead p 1 = true := by
    have held : (scope profile base s).protected p := hit.imp id (fun h => .inl h)
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      perms p held, lazy p hit]
      using layout.read p hit
  have write (p : Word) (hit : (scope profile base s).exclusive p) :
      entered.mem.canWrite p 1 = true := by
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perms p (.inr hit)] using layout.write p hit
  have rootCode (p : Word) (hit : encodeShared base p) : (scope profile base s).shared p :=
    .inr (.inr (.inr (.inr (.inr (.inr hit)))))
  have reads (p : Word) (hit : PointEncode.ARM64.readFootprint (encodeBase base) entered p) :
      (scope profile base s).shared p ∨ (pointSlot s).Contains p := by
    rcases hit with code | power | mul | freeze | exponent | input
    · exact .inl (rootCode p (.inl code))
    · exact .inl (rootCode p (.inr (.inl power)))
    · exact .inl (rootCode p (.inr (.inr (.inl mul))))
    · exact .inl (rootCode p (.inr (.inr (.inr (.inl freeze)))))
    · exact .inl (rootCode p (.inr (.inr (.inr (.inr exponent)))))
    · exact .inr (inputSlot ▸ input)
  refine ⟨entered, args.pc, args.alive, image.encoder, image.power, image.multiplier, image.freeze,
    image.encoderFits, ?_, image.powerFits, image.multiplierFits, image.freezeFits,
    image.exponentFits, ?_, outputSlot ▸ layout.outputValid, ?_, ?_, ?_, ?_, ?_,
    valid, image.literal, ?_, ?_, fun p hit => read p (.inr (inFrame p hit)),
    fun p hit => write p (.inl (inFrame p hit)), ?_, ?_, ?_, ?_⟩
  · have aligned := layout.baseAligned
    rw [encodeBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (base.toNat + 3792) % 8 = 0
    omega
  · rw [inputSlot]
    exact regionSlice_valid _ _ _ layout.frameValid (by change _ ≤ 1504; decide)
  · rw [sp]
    have := layout.enough
    omega
  · change (entered.readReg64 .x0).toNat % 8 = 0
    rw [args.point, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (before.sp.toNat + 64) % 8 = 0
    rw [← args.stack]
    omega
  · rw [outputSlot]
    exact layout.outputAligned
  · exact beq_iff_eq.mpr (stack_mask _ spAlign)
  · rw [args.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
    change (base.toNat + 76) % 4 = 0
    have := layout.baseAligned
    omega
  · intro p hit
    rw [inputSlot] at hit
    exact read p (.inr (sliceInside layout (by decide : 1280 + 128 ≤ 1504) p hit))
  · intro p hit
    exact read p (.inl (rootCode p (.inr (.inr (.inr (.inr hit))))))
  · intro p hit
    rw [outputSlot] at hit
    exact write p (.inr hit)
  · intro p stackHit sharedHit
    rcases reads p sharedHit with code | input
    · exact layout.sharedSeparate p code (.inl (inFrame p stackHit))
    · rw [stackSlot] at stackHit
      exact regionSlices_disjoint _ 768 448 1280 128 layout.frameValid
        (by decide) (by change _ ≤ 1504; decide) p ⟨stackHit, input⟩
  · intro p outputHit sharedHit
    rw [outputSlot] at outputHit
    rcases reads p sharedHit with code | input
    · exact layout.sharedSeparate p code (.inr outputHit)
    · exact layout.stackOutput p ⟨sliceInside layout (by decide : 1280 + 128 ≤ 1504) p input, outputHit⟩
  · intro p h
    rw [outputSlot] at h
    exact layout.stackOutput p ⟨inFrame p h.1, h.2⟩

open PointMul.ARM64 (inputScalar inputPoint outputPoint roundStack RoundWorkspace doubleBase addBase)
open Crypto.HMACSHA256 (stackRegion_slice)

structure MulImage (base : Word) (s : State) : Prop where
  wrapper : (PointMul.ARM64.pointMulProgram (mulBase base)).CodeLoaded s.mem
  basePointFits : (basePointRegion base).Valid
  doubleText : (PointDouble.ARM64.program (doubleBase (mulBase base))).CodeLoaded s.mem
  doubleChild : ∀ op, (PointDouble.ARM64.childImage (doubleBase (mulBase base)) op).CodeLoaded s.mem
  doubleFits : (PointDouble.ARM64.wrapperRegion (doubleBase (mulBase base))).Valid
  doubleChildFits : ∀ op, (PointDouble.ARM64.childRegion (doubleBase (mulBase base)) op).Valid
  addText : (PointAdd.ARM64.program (addBase (mulBase base))).CodeLoaded s.mem
  addChild : ∀ op, (PointAdd.ARM64.childImage (addBase (mulBase base)) op).CodeLoaded s.mem
  addFits : (PointAdd.ARM64.wrapperRegion (addBase (mulBase base))).Valid
  addChildFits : ∀ op, (PointAdd.ARM64.childRegion (addBase (mulBase base)) op).Valid
  coefficientFits : (PointAdd.ARM64.coefficientRegion (addBase (mulBase base))).Valid
  coefficientLoaded : ∀ i : Fin 32, UInt8.ofBitVec (s.mem.read8
    ((PointAdd.ARM64.coefficientRegion (addBase (mulBase base))).base + BitVec.ofNat 64 i.val)) =
      PointAdd.ARM64.coefficientBytes[i.val]!

def mulInvocation {profile base s before entered}
    (layout : Layout profile base s) (args : MulArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (image : MulImage base entered)
    (valid : PointEncode.WellFormed (PointAdd.ARM64.pointAt entered (inputPoint entered).base))
    (perms : ∀ p, (scope profile base s).protected p → entered.mem.perm p = s.mem.perm p)
    (lazy : ∀ p, (scope profile base s).shared p ∨ (frame s).Contains p →
      entered.mem.isLazyFree p = s.mem.isLazyFree p) :
    PointMul.ARM64.Invocation (mulBase base) := by
  have slots := mulRegions args stack
  have stackSlot := slots.1
  have resultSlot := slots.2.1
  have secretSlot := slots.2.2.1
  have pointRegion := slots.2.2.2
  have h := layout.enough
  have lower : (288#64 : Word).toNat ≤ s.sp.toNat := Nat.le_trans (by decide : 288 ≤ 1504) h
  have sp : entered.sp.toNat = s.sp.toNat - 288 := by
    rw [args.stack, stack, BitVec.toNat_sub_of_le lower]
    rfl
  let work := { entered with sp := entered.sp - 480#64 }
  have workSP : work.sp.toNat = s.sp.toNat - 768 := by
    change (entered.sp - 480#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 480 ≤ entered.sp.toNat; rw [sp]; omega), sp]
    change s.sp.toNat - 288 - 480 = s.sp.toNat - 768
    omega
  have workSlot : roundStack work = regionSlice (frame s) 0 1120 := by
    change (⟨entered.sp - 480#64 - 736#64, 1120⟩ : Region) = _
    rw [args.stack, stack, frame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have stackIn (p : Word) (hit : (PointMul.ARM64.stackRegion entered).Contains p) : (frame s).Contains p := by
    rw [stackSlot] at hit
    exact sliceInside layout (by decide : 0 + 1216 ≤ 1504) p hit
  have workIn (p : Word) (hit : (roundStack work).Contains p) : (frame s).Contains p := by
    rw [workSlot] at hit
    exact sliceInside layout (by decide : 0 + 1120 ≤ 1504) p hit
  have read (p : Word) (hit : (scope profile base s).shared p ∨ (frame s).Contains p) :
      entered.mem.canRead p 1 = true := by
    have held : (scope profile base s).protected p := hit.imp id (fun h => .inl h)
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      perms p held, lazy p hit]
      using layout.read p hit
  have write (p : Word) (hit : (frame s).Contains p) : entered.mem.canWrite p 1 = true := by
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perms p (.inr (.inl hit))] using layout.write p (.inl hit)
  have asShared (p : Word) (hit : mulShared base p) : (scope profile base s).shared p :=
    .inr (.inr (.inr (.inr (.inr (.inl hit)))))
  have pointRead (p : Word) (hit : (inputPoint entered).Contains p) : (scope profile base s).shared p := by
    rw [pointRegion] at hit
    exact .inr (.inr (.inl hit))
  have align := layout.stackAligned
  have workspace : RoundWorkspace (mulBase base) work := by
    refine ⟨?_, ?_, ?_, ?_, fun p hit => read p (.inr (workIn p hit)),
      fun p hit => write p (workIn p hit), ?_, ?_, ?_, image.doubleText, image.doubleChild,
      image.doubleFits, image.doubleChildFits, image.addText, image.addChild, image.addFits,
      image.addChildFits, image.coefficientFits, image.coefficientLoaded, ?_⟩
    · rw [workSP]
      omega
    · rw [workSP]
      have := s.sp.isLt
      omega
    · apply beq_iff_eq.mpr
      apply stack_mask
      rw [workSP]
      omega
    · rw [mulBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
      change (base.toNat + 2384) % 8 = 0
      have := layout.baseAligned
      omega
    · exact fun p scratch code => layout.sharedSeparate p (asShared p (.inr (.inl code))) (.inl (workIn p scratch))
    · exact fun p scratch code => layout.sharedSeparate p (asShared p (.inr (.inr (.inl code)))) (.inl (workIn p scratch))
    · exact fun p h => layout.sharedSeparate p (asShared p (.inr (.inr (.inr h.2)))) (.inl (workIn p h.1))
    · exact fun p coef => read p (.inl (asShared p (.inr (.inr (.inr coef)))))
  refine ⟨entered, args.pc, args.alive, image.wrapper, ?_, ?_, fun p hit => read p (.inr (stackIn p hit)),
    fun p hit => write p (stackIn p hit), ?_, fun p hit => read p (.inl (pointRead p hit)), ?_,
    valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, workspace, ?_⟩
  · rw [sp]
    omega
  · apply beq_iff_eq.mpr
    apply stack_mask
    rw [sp]
    omega
  · rw [pointRegion]
    exact image.basePointFits
  · exact fun p h => layout.sharedSeparate p (pointRead p h.2) (.inl (stackIn p h.1))
  · rw [secretSlot]
    exact regionSlice_valid _ _ _ layout.frameValid (by change _ ≤ 1504; decide)
  · intro p hit
    rw [secretSlot] at hit
    exact read p (.inr (sliceInside layout (by decide : 1216 + 32 ≤ 1504) p hit))
  · rw [stackSlot, secretSlot]
    exact regionSlices_disjoint _ 0 1216 1216 32 layout.frameValid
      (by decide) (by change _ ≤ 1504; decide)
  · rw [resultSlot]
    exact regionSlice_valid _ _ _ layout.frameValid (by change _ ≤ 1504; decide)
  · intro p hit
    rw [resultSlot] at hit
    exact write p (sliceInside layout (by decide : 1280 + 128 ≤ 1504) p hit)
  · rw [stackSlot, resultSlot]
    exact regionSlices_disjoint _ 0 1216 1280 128 layout.frameValid
      (by decide) (by change _ ≤ 1504; decide)
  · intro p h
    have result := h.1
    rw [resultSlot] at result
    exact layout.sharedSeparate p (pointRead p h.2)
      (.inl (sliceInside layout (by decide : 1280 + 128 ≤ 1504) p result))
  · rw [resultSlot, secretSlot]
    exact fun p h => regionSlices_disjoint _ 1216 32 1280 128 layout.frameValid
      (by decide) (by change _ ≤ 1504; decide) p ⟨h.2, h.1⟩
  · rw [args.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
    change (base.toNat + 64) % 4 = 0
    have := layout.baseAligned
    omega
  · exact fun p h => layout.sharedSeparate p (asShared p (.inr (.inr (.inr h.2)))) (.inl (stackIn p h.1))

def mulScope {profile base s before entered}
    (layout : Layout profile base s) (args : MulArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (c : PointMul.ARM64.Invocation (mulBase base))
    (original : c.cpu = entered) :
    PointEncode.ARM64.IncludedScope (PointMul.ARM64.borrow (mulBase base) c.cpu)
      (scope profile base s) := by
  rw [original]
  exact mulIncluded layout args stack

def encodeScope {profile base s before entered}
    (layout : Layout profile base s) (args : EncodeArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (destination : before.readReg64 .x19 = s.readReg64 .x1)
    (c : PointEncode.ARM64.Invocation (encodeBase base)) (original : c.cpu = entered) :
    PointEncode.ARM64.IncludedScope (PointEncode.ARM64.borrow (encodeBase base) c.cpu)
      (scope profile base s) := by
  rw [original]
  exact encodeIncluded layout args stack destination

theorem multiplyStage {profile base s before entered}
    (layout : Layout profile base s) (args : MulArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (c : PointMul.ARM64.Invocation (mulBase base))
    (original : c.cpu = entered) (env : BorrowEnvironment (scope profile base s) (fun _ => True))
    (tick : Nat) :
    let envChild := (mulScope layout args stack c original).environment env tick
    ∃ out events,
      Crypto.ARM64.Linked.LinkedSchedule (PointMul.ARM64.image (mulBase base)) envChild 0 c.cpu events out ∧
      (∀ fpcr, PointMul.ARM64.FramedSchedule (mulBase base) envChild PointMul.ARM64.framedStep
        (PointMul.ARM64.framedAmbient envChild) 0 ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ 847701 ∧ PointMul.ARM64.ActualResult c out ∧
      (∀ event ∈ events, CallAccess (PointMul.ARM64.borrow (mulBase base) c.cpu) (observedAccessEvent event)) ∧
      ∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event) := by
  let inside := mulScope layout args stack c original
  obtain ⟨out, events, run, length, value, owned⟩ :=
    PointMul.ARM64.actualResult c (inside.environment env tick)
  exact ⟨out, events, run, PointMul.ARM64.scheduledFPCR run, length, value, owned,
    fun e present => inside.access (owned e present)⟩

theorem encodeStage {profile base s before entered}
    (layout : Layout profile base s) (args : EncodeArguments base before entered)
    (stack : before.sp = s.sp - 288#64) (destination : before.readReg64 .x19 = s.readReg64 .x1)
    (c : PointEncode.ARM64.Invocation (encodeBase base)) (original : c.cpu = entered)
    (env : BorrowEnvironment (scope profile base s) (fun _ => True)) (tick : Nat) :
    let envChild := (encodeScope layout args stack destination c original).environment env tick
    ∃ out events,
      PointEncode.ARM64.NativePath (encodeBase base) envChild 0 c.cpu events out ∧
      (∀ fpcr, PointEncode.ARM64.FramedExecution (encodeBase base) envChild
        PointEncode.ARM64.framedModelStep (PointEncode.ARM64.framedModelEnvironment envChild)
        0 ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ PointEncode.ARM64.instructionBound ∧ PointEncode.ARM64.ReferenceResult c out ∧
      (∀ event ∈ events, CallAccess (PointEncode.ARM64.borrow (encodeBase base) c.cpu) (observedAccessEvent event)) ∧
      ∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event) := by
  let inside := encodeScope layout args stack destination c original
  obtain ⟨out, events, run, length, value, owned⟩ :=
    PointEncode.ARM64.actual_reference c (inside.environment env tick)
  exact ⟨out, events, run, run.framed, length, value, owned, fun e present => inside.access (owned e present)⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
