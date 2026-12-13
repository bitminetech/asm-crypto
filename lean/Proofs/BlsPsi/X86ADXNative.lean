import Proofs.BlsPsi.X86ADXThroughAffine
import Proofs.BlsPsi.X86ADXMulResult
import Proofs.BlsFpNeg.X86ReplayCore

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

inductive Native {base : Val} (c : Invocation base) : Cpu → List Event → Cpu → Prop where
  | wrapper {s t : Cpu} {events : List Event} :
      LinkedReplay (wrapper base) c.authority s events t → Native c s events t
  | affine {t : Cpu} {events : List Event} :
      Crypto.BlsG2Affine.X86_64.Path (affineCall c).cpu (affineCall c).authority
        (affineCall c).cpu events t → Native c (affineCPU base c.cpu) events t
  | negate {s t : Cpu} {events : List Event} :
      Neg.Replay BlsFpNeg.StandardImage.x86Instructions (Child.negX.base base) c.authority s Neg.program events t →
      Native c s events t
  | multiply {s t : Cpu} {events : List Event} {y : Bool} :
      MulPlaced c y s → Mul.Path s c.authority s events t → Native c s events t
  | append {s t u : Cpu} {front tail : List Event} :
      Native c s front t → Native c t tail u → Native c s (front ++ tail) u

inductive Scheduled {base : Val} (c : Invocation base) (env : Environment (scope base c.cpu)) :
    Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s events t} :
      LinkedSchedule (Crypto.BlsPsi.X86_64.ADX.wrapper base) c.authority env tick s events t →
      Scheduled c env tick s events t
  | affine {tick s events t} :
      Crypto.BlsG2Affine.X86_64.ScheduledPath (affineCall c).cpu (affineCall c).authority env tick s events t →
      Scheduled c env tick s events t
  | negate {tick s events t} :
      BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions (Child.negX.base base) c.authority env tick s events t →
      Scheduled c env tick s events t
  | multiply {tick s events t} {origin : Cpu} :
      LinkedSchedule (BlsFp2MulStandard.X86_64.family profileHasADX origin.rip)
        c.authority env tick s events t →
      Scheduled c env tick s events t
  | append {tick s mid t front tail} :
      Scheduled c env tick s front mid → Scheduled c env (tick+front.length) mid tail t →
      Scheduled c env tick s (front ++ tail) t

private theorem neg_inside {base : Val} (c : Invocation base) (i : Nat)
    (fits : i < byteLength BlsFpNeg.StandardImage.x86Instructions) :
    (scope base c.cpu).protected (Child.negX.base base+BitVec.ofNat 64 i) :=
  .inl (.inl ⟨.negate,caller_region_contains_offset (Image.negate.extent c.cpu base) (c.valid .negate) i fits⟩)

private theorem mul_inside {base : Val} {c : Invocation base} {s : Cpu} {y : Bool}
    (g : MulPlaced c y s) (j : Mul.ImageId) (i : Nat) (fits : i < byteLength (Mul.imageBytes j)) :
    (scope base c.cpu).protected (Mul.imageAddress s.rip j+BitVec.ofNat 64 i) := by
  rw [g.pc]
  exact .inl (.inl ⟨.multiply j,caller_region_contains_offset ((Image.multiply j).extent c.cpu base)
    (c.valid (.multiply j)) i fits⟩)

theorem Native.borrowed {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (native : Native c s events t) :
    ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction native with
  | wrapper walk => exact walk.borrowed_accesses c.permissions
  | affine walk => exact walk.rights (affine_under_parent c)
  | negate walk => exact walk.borrowed_accesses c.permissions
  | multiply _ walk => exact walk.borrowed_accesses c.permissions
  | append _ _ first last =>
    intro e h
    exact (List.mem_append.mp h).elim (first e) (last e)

set_option maxRecDepth 16500 in
set_option maxHeartbeats 6500000 in
theorem Native.schedule {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (native : Native c s events t) (env : Environment (scope base c.cpu)) (tick : Nat)
    (m : Mem) (agree : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    ∃ out, Scheduled c env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed (scope base c.cpu) t.mem.read out.read := by
  induction native generalizing tick m with
  | wrapper path =>
    have text (i : Unit) (j : Nat) (fits : j < byteLength ((Crypto.BlsPsi.X86_64.ADX.wrapper base).bytes i)) :
        (scope base c.cpu).protected ((Crypto.BlsPsi.X86_64.ADX.wrapper base).address i+BitVec.ofNat 64 j) :=
      .inl (.inl ⟨.wrapper,caller_region_contains_offset (Image.wrapper.extent c.cpu base) (c.valid .wrapper) j fits⟩)
    obtain ⟨mem,walk,kept⟩ := path.scheduled env c.permissions text tick m agree
    exact ⟨mem,.wrapper walk,kept⟩
  | affine path =>
    obtain ⟨mem,walk,kept⟩ := path.scheduled env (affine_under_parent c) (affine_image_parent c) tick m agree
    exact ⟨mem,.affine walk,kept⟩
  | negate path =>
    obtain ⟨mem,walk,kept⟩ := path.scheduled env c.permissions (neg_inside c) tick m agree
    exact ⟨mem,.negate walk,kept⟩
  | multiply bound path =>
    obtain ⟨mem,walk,kept⟩ := path.scheduled env c.permissions (mul_inside bound) tick m agree
    exact ⟨mem,.multiply walk,kept⟩
  | @append start mid out front tail _ _ first last =>
    obtain ⟨mn,head,agrees⟩ := first tick m agree
    obtain ⟨mt,rest,kept⟩ := last (tick+front.length) mn agrees
    exact ⟨mt,.append head rest,kept⟩

theorem Native.platform {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (native : Native c s events t) : platformState t = platformState s := by
  induction native with
  | wrapper run => exact run.keeps_platform
  | affine run => exact run.platform
  | negate run => exact run.keeps_platform
  | multiply _ run => exact run.keeps_platform
  | append _ _ left right => exact right.trans left

end Crypto.BlsPsi.X86_64.ADX
