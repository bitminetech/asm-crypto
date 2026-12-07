import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMScaleView

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_pc view_sp view_live view_reg view_mem restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Scaled {base : Address} (s t : State) : Prop where
  value : (coeffs t.mem (Scale.layout s).output).values =
    BlsFp2MulFp.reference (coeffs s.mem (Scale.layout s).input).bytes
      (readWords s.mem (Scale.layout s).scalar).bytes
  returns : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : PlatformFrame s t
  outside : ∀ p, ¬(scaleOutput s).Contains p → ¬(Scale.stack s).Contains p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem scale_serial {base : Address} {s : State} (entry : ScaleEntry (multiplyAt base) s) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Scaled (base := base) s out ∧
      Scale.CallRun (multiplyAt base) (scaleView entry).cpu events := by
  let child := scaleView entry
  let area := Scale.scopeAt (multiplyAt base) s
  obtain ⟨events,small,native,wrapped⟩ := BlsFp2MulFp.ARM64.full_run child
  obtain ⟨out,path,equiv,frame⟩ := restore_linked_path (scope := area) (embed_multiply small) s rfl
  let reduced := view area out
  have nativeValue := native.value
  change (coeffs (BlsFp2MulFp.ARM64.complete child.cpu).mem (Scale.layout s).output).values =
    BlsFp2MulFp.reference (coeffs child.cpu.mem (Scale.layout s).input).bytes
      (readWords child.cpu.mem (Scale.layout s).scalar).bytes at nativeValue
  rw [equiv,show child.cpu = view area s from rfl,view_mem,view_mem,coeffs_view,coeffs_view,words_view] at nativeValue
  refine ⟨out,events,path,⟨nativeValue,?_,?_,?_,?_,?_,?_⟩,wrapped⟩
  · rw [← view_pc area out,← equiv,native.returns]
    rfl
  · rw [← view_sp area out,← equiv,native.stack]
    rfl
  · rw [← view_live area out,← equiv]
    exact native.live
  · intro i
    rw [← view_reg area out,← equiv,native.saved i]
    rfl
  · refine platform_of_x18 ?_ ?_ ?_ ?_
    · rw [← view_reg area out,← equiv]
      exact native.platform.regs 18#5 (by decide)
    · exact (congrArg State.vregs equiv).symm.trans native.platform.vectors
    · exact (congrArg State.fpsr equiv).symm.trans native.platform.fpsr
    · exact (congrArg State.tpidrEl0 equiv).symm.trans native.platform.threadPointer
  · exact fun p output scratch => frame p (fun h => h.elim output scratch)

private theorem scale_site_length {base : Address} {site : BlsFp2MulFp.Site} {s : State}
    {events} (run : BlsFp2MulFp.ARM64.SiteRun base site s events) :
    events.length = BlsFp2MulFp.ARM64.siteLength site := by
  obtain ⟨head,tail,first,last,rfl⟩ := run.spec
  simp only [BlsFp2MulFp.ARM64.siteLength,List.length_append,List.length_singleton,
    first.event_count,last.event_count]

theorem scale_length {base : Address} {s : State} {events} (run : Scale.CallRun base s events) :
    events.length = BlsFp2MulFp.ARM64.stepCount := by
  obtain ⟨body,endObs,core,finish,rfl⟩ := run.spec
  obtain ⟨h,a,b,head,low,high,rfl⟩ := core.spec
  simp only [BlsFp2MulFp.ARM64.stepCount,List.length_append,head.event_count,scale_site_length low,
    scale_site_length high,finish.event_count]

theorem scale_paired {base : Address} {s t : State}
    (a : ScaleEntry (multiplyAt base) s) (b : ScaleEntry (multiplyAt base) t)
    (same : Scale.SamePublic s t) :
    ∃ outA outB events, events.length = BlsFp2MulFp.ARM64.stepCount ∧
      LinkedExecution (imageAt base) s events outA ∧ Scaled (base := base) s outA ∧
      LinkedExecution (imageAt base) t events outB ∧ Scaled (base := base) t outB := by
  obtain ⟨outA,eventsA,runA,rA,childA⟩ := scale_serial a
  obtain ⟨outB,eventsB,runB,rB,childB⟩ := scale_serial b
  have shared : Scale.SamePublic (scaleView a).cpu (scaleView b).cpu := ⟨same.pc,same.stack,same.input,same.output,same.scalar,same.link⟩
  have sameEvents := BlsFp2MulFp.ARM64.public_trace (scaleView a) (scaleView b) shared childA childB
  rw [← sameEvents] at runB
  exact ⟨outA,outB,eventsA,scale_length childA,runA,rA,runB,rB⟩

end Crypto.BlsPsi2.ARM64
