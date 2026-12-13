import Proofs.BlsPsi2.X86ADXScaleAdmission
import Proofs.BlsFp2MulFpStandard.X86Ambient
import Proofs.BlsFp2MulFpStandard.X86Trace

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXThroughScale : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def scaleCall {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :=
  scale_invocation (scale_setup prior).2 (scale_values prior (scale_setup prior).2)

theorem scale_call_cpu {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    (scaleCall prior).cpu = scaleCPU base s := rfl

namespace Scale
export Crypto.BlsFp2MulFpStandard.X86_64 (Run native family events SamePublic paired stepCount)
end Scale

abbrev ScalePath {base : Val} (c : Scale.Call scaleAccelerated base) :=
  Crypto.X86_64.Linked.LinkedReplay (Scale.family scaleAccelerated base) (Scale.clipped c) c.cpu

structure ScaleTrace {base : Val} (c : Scale.Call scaleAccelerated base) (seen : List Event) : Prop where
  complete : ∃ head low mid high tail, Scale.Run c head low mid high tail ∧
    seen = Scale.events c head low mid high tail

structure ScaleResult {base : Val} (c : Scale.Call scaleAccelerated base) (out : Cpu) : Prop where
  value : Crypto.BlsFp2MulFpStandard.X86_64.coefficientValues out (Scale.dst c.cpu) =
    Crypto.BlsFp2MulFp.reference (Crypto.BlsFp2MulFpStandard.X86_64.resultWords c.cpu (Scale.left c.cpu))
      (Crypto.BlsFpNeg.X86_64.memoryWords c.cpu (Scale.right c.cpu).base).bytes
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (Scale.outerLink c.cpu).base
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)
  platform : platformState out = platformState c.cpu

private theorem replace_self_memory (s : Cpu) : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl

attribute [local irreducible] Crypto.BlsFp2MulFpStandard.X86_64.native in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem scale_run {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    ∃ seen, ScalePath (scaleCall prior) seen (Scale.native scaleAccelerated (Child.scale.base base) (scaleCPU base s)) ∧
      ScaleResult (scaleCall prior) (Scale.native scaleAccelerated (Child.scale.base base) (scaleCPU base s)) ∧
      ScaleTrace (scaleCall prior) seen := by
  let call := scaleCall prior
  obtain ⟨h,l,m,u,t,run⟩ := Crypto.BlsFp2MulFpStandard.X86_64.build_run call
  let final := Scale.native scaleAccelerated (Child.scale.base base) call.cpu
  have result := run.verified_result final.mem (KeepsBorrowed.refl _ final.mem.read)
  have shape : ({Scale.native scaleAccelerated (Child.scale.base base) call.cpu with mem := final.mem} : Cpu) = final :=
    replace_self_memory final
  rw [shape] at result
  have composed := run.before_tail.append run.tail
  have value := result.value
  rw [Crypto.BlsFp2MulFpStandard.ethlib_agreement _ _
    (by simpa only [Crypto.BlsFp2MulFpStandard.X86_64.resultWords,Crypto.BlsFpNeg.ofLE_words]
      using call.canonicalLeft false)
    (by simpa only [Crypto.BlsFp2MulFpStandard.X86_64.resultWords,Crypto.BlsFpNeg.ofLE_words]
      using call.canonicalLeft true)
    (by simpa only [Crypto.BlsFpNeg.ofLE_words] using call.canonicalRight)] at value
  exact ⟨_,composed,⟨value,result.stack,result.returns,result.live,result.saved,result.platform⟩,⟨h,l,m,u,t,run,rfl⟩⟩

private theorem scale_scope_included {base : Val} {c : Invocation base} {s t : Cpu} (e : ScaleEntry c s t) (p : Val) :
    (Scale.scope scaleAccelerated (Child.scale.base base) t).protected p → (scope base c.cpu).protected p := by
  let g := scale_geometry e
  let w := scale_windows c
  intro h
  rcases h with (wrapper | scalarCode | literal | src | scalar | link) | stack | dst
  · exact .inl (.inl ⟨.scale .wrapper,wrapper⟩)
  · exact .inl (.inl ⟨.scale (Scale.scalarImage scaleAccelerated),scalarCode⟩)
  · have address := e.pc
    rw [← address] at literal
    exact .inl (.inr (.inl (.inr (.inr (.inl (g.pool ▸ literal))))))
  · exact .inr (.inr (scratch_inside c p (w.sourceInside p (g.input ▸ src))))
  · exact .inl (.inr (.inl (.inl (g.scalar ▸ scalar))))
  · exact .inr (.inr (callSlot_inside c p (g.link ▸ link)))
  · exact .inr (.inr (scaleFrame_inside c p (g.stack ▸ stack)))
  · exact .inr (.inl (w.outputInside p (g.output ▸ dst)))

theorem scale_under_parent {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    ScopedAuthority (scope base c.cpu) (Scale.clipped (scaleCall prior)) := by
  have e := (scale_setup prior).2
  let clippedRights := Scale.clipped_scoped (scaleCall prior)
  exact ⟨fun p h => scale_scope_included e p (clippedRights.read p h),
    fun p h => c.permissions.write p h.1, fun p h => scale_scope_included e p (clippedRights.exec p h)⟩

theorem scale_schedule {base : Val} {c : Invocation base} {s out : Cpu} {seen : List Event}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (path : ScalePath (scaleCall prior) seen out)
    (env : Environment (scope base c.cpu)) (tick : Nat) (m : Mem)
    (agree : KeepsBorrowed (scope base c.cpu) (scaleCall prior).cpu.mem.read m.read) :
    ∃ finish, LinkedSchedule (Scale.family scaleAccelerated (Child.scale.base base))
      (Scale.clipped (scaleCall prior)) env tick {(scaleCall prior).cpu with mem := m} seen {out with mem := finish} ∧
      KeepsBorrowed (scope base c.cpu) out.mem.read finish.read := by
  have held (i : Scale.ImageId) (j : Nat) (fits : j < byteLength ((Scale.family scaleAccelerated (Child.scale.base base)).bytes i)) :
      (scope base c.cpu).protected ((Scale.family scaleAccelerated (Child.scale.base base)).address i + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨.scale i, caller_region_contains_offset _ (c.valid (.scale i)) j fits⟩)
  exact path.scheduled env (scale_under_parent prior) held tick m agree

theorem scale_trace_length {base : Val} {c : Scale.Call scaleAccelerated base} {events : List Event}
    (report : ScaleTrace c events) : events.length = Scale.stepCount scaleAccelerated := by
  obtain ⟨h,l,m,u,t,run,rfl⟩ := report.complete
  exact run.event_count

end Crypto.BlsPsi2.X86_64.ADX
