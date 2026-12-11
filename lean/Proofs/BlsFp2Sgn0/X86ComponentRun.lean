import Proofs.BlsFpCanonical.X86StandardEqual
import Proofs.BlsFp2Sgn0.X86PrepareComponent
import Proofs.BlsFpCanonical.X86Equal

namespace Crypto.BlsFp2Sgn0.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)

variable {base : Val} {parent : Invocation base} {upper : Bool} {actual : Cpu}

structure ComponentResult (g : ChildPoint parent upper actual) (final : Cpu) : Prop where
  bytes : (readLimbs final.mem (scratch parent.cpu).base).bytes =
    Crypto.BlsFpCanonical.referenceBytes (readLimbs actual.mem (coefficient parent.cpu upper).base).bytes
  statusCode : final.regs.get .rax = 0#64
  returns : final.rip = actual.mem.readSize .q (stack actual)
  stack : final.regs.get .rsp = stack actual + 8#64
  live : final.ms = none
  saved : ∀ r : Fin 6, final.regs.get (savedReg r) = actual.regs.get (savedReg r)
  platform : platformState final = platformState actual
  frame : ∀ p, ¬(childScope base actual).exclusive p → final.mem.read p = actual.mem.read p

def ComponentTrace (g : ChildPoint parent upper actual) (seen : List Event) : Prop :=
  ∃ a b d, Crypto.BlsFpCanonical.X86_64.StandardCall.Path g.invocation a b d ∧
    seen = a ++ [Crypto.BlsFpCanonical.X86_64.StandardCall.callEvent g.invocation.cpu] ++ b ++ d

theorem ComponentTrace.same_public {other : Invocation base} {t : Cpu} {x y : List Event}
    {a : ChildPoint parent upper actual} {b : ChildPoint other upper t}
    (same : Crypto.BlsFpCanonical.X86_64.StandardCall.SamePublic a.invocation b.invocation)
    (first : ComponentTrace a x) (second : ComponentTrace b y) : x = y := by
  obtain ⟨_, _, _, p, rfl⟩ := first
  obtain ⟨_, _, _, q, rfl⟩ := second
  exact Crypto.BlsFpCanonical.X86_64.StandardCall.public_trace same p q

theorem ComponentTrace.length_le {g : ChildPoint parent upper actual} {seen : List Event}
    (trace : ComponentTrace g seen) : seen.length ≤ Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound := by
  obtain ⟨_, _, _, path, rfl⟩ := trace
  simp only [List.length_append, List.length_singleton, path.wrapper.event_count, path.inner.event_count,
    path.tail.event_count, Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound, Nat.le_refl]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ChildPoint.native (g : ChildPoint parent upper actual) :
    ∃ out seen, LinkedReplay (family base) parent.authority actual seen out ∧
      ComponentResult g out ∧ ComponentTrace g seen := by
  let c := g.invocation
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpCanonical.X86_64.StandardCall.native_path c
  have result := Crypto.BlsFpCanonical.X86_64.StandardCall.transport c (m := (Crypto.BlsFpCanonical.X86_64.StandardCall.finished c.cpu).mem)
    (fun _ _ => rfl) path.linked.keeps_platform
  have value := result.bytes
  change (readLimbs (Crypto.BlsFpCanonical.X86_64.StandardCall.finished c.cpu).mem
      (Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion actual).base).bytes =
    Crypto.BlsFpCanonical.referenceBytes (readLimbs actual.mem (Crypto.BlsFpCanonical.X86_64.StandardCall.inputRegion actual).base).bytes at value
  rw [g.output_region, g.input_region] at value
  refine ⟨_, _, lift_child path.linked, ⟨value, result.statusCode, result.pc, result.stack, result.live, result.saved, result.platform, ?_⟩,
    a, b, d, path, rfl⟩
  intro p outside
  exact Crypto.BlsFpCanonical.X86_64.StandardCall.outside_writes c p (fun hit => outside (.inr hit)) (fun hit => outside (.inl hit))

end Crypto.BlsFp2Sgn0.X86_64
