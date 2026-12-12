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
    (perms : ∀ p, entered.mem.perm p = s.mem.perm p)
    (lazy : ∀ p, entered.mem.isLazyFree p = s.mem.isLazyFree p) :
    PointEncode.ARM64.Invocation (encodeBase base) := by
  obtain ⟨stackSlot, inputSlot, outputSlot⟩ := encodeRegions args stack destination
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
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, perms, lazy]
      using layout.read p hit
  have write (p : Word) (hit : (scope profile base s).exclusive p) :
      entered.mem.canWrite p 1 = true := by
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perms] using layout.write p hit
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
      ∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event) := by
  let inside := mulScope layout args stack c original
  obtain ⟨out, events, run, length, value, owned⟩ :=
    PointMul.ARM64.actualResult c (inside.environment env tick)
  exact ⟨out, events, run, PointMul.ARM64.scheduledFPCR run, length, value,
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
      ∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event) := by
  let inside := encodeScope layout args stack destination c original
  obtain ⟨out, events, run, length, value, owned⟩ :=
    PointEncode.ARM64.actual_reference c (inside.environment env tick)
  exact ⟨out, events, run, run.framed, length, value, fun e present => inside.access (owned e present)⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
