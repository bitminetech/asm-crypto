import Proofs.BlsClearCofactor.X86Included
import Proofs.BlsPsi.X86ADXAmbient

namespace Crypto.BlsPsi.X86_64.ADX.Cofactor
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment byteView)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.BlsPsi2 (readState)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsClearCofactor.X86_64 (Included)
variable {wide : BorrowScope}

inductive Lifted {base : Val} (c : Invocation base) (env : Environment wide) :
    Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s events t} :
      LinkedSchedule (Crypto.BlsPsi.X86_64.ADX.wrapper base) c.authority env tick s events t →
      Lifted c env tick s events t
  | affine {tick s events t} :
      Crypto.BlsG2Affine.X86_64.ScheduledPath (affineCall c).cpu (affineCall c).authority env tick s events t →
      Lifted c env tick s events t
  | negate {tick s events t} :
      BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions (Child.negX.base base) c.authority env tick s events t →
      Lifted c env tick s events t
  | multiply {tick s events t} {origin : Cpu} :
      LinkedSchedule (BlsFp2MulStandard.X86_64.family profileHasADX origin.rip)
        c.authority env tick s events t →
      Lifted c env tick s events t
  | append {tick s mid t front tail} :
      Lifted c env tick s front mid → Lifted c env (tick+front.length) mid tail t →
      Lifted c env tick s (front ++ tail) t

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

theorem schedule {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (native : Native c s events t) (inc : Included (scope base c.cpu) wide) (env : Environment wide) (tick : Nat)
    (m : Mem) (agree : KeepsBorrowed wide s.mem.read m.read) :
    ∃ out, Lifted c env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed wide t.mem.read out.read := by
  induction native generalizing tick m with
  | wrapper path =>
    have text (i : Unit) (j : Nat) (fits : j < byteLength ((Crypto.BlsPsi.X86_64.ADX.wrapper base).bytes i)) :
        (scope base c.cpu).protected ((Crypto.BlsPsi.X86_64.ADX.wrapper base).address i+BitVec.ofNat 64 j) :=
      .inl (.inl ⟨.wrapper,caller_region_contains_offset (Image.wrapper.extent c.cpu base) (c.valid .wrapper) j fits⟩)
    obtain ⟨mem,walk,kept⟩ := path.scheduled env (inc.rights c.permissions) (fun i j fit => inc.held _ (text i j fit)) tick m agree
    exact ⟨mem,.wrapper walk,kept⟩
  | affine path =>
    obtain ⟨mem,walk,kept⟩ := path.scheduled env (inc.rights (affine_under_parent c)) ⟨fun i j fit => inc.held _ ((affine_image_parent c).code i j fit)⟩ tick m agree
    exact ⟨mem,.affine walk,kept⟩
  | negate path =>
    obtain ⟨mem,walk,kept⟩ := path.scheduled env (inc.rights c.permissions) (fun i fit => inc.held _ (neg_inside c i fit)) tick m agree
    exact ⟨mem,.negate walk,kept⟩
  | multiply bound path =>
    obtain ⟨mem,walk,kept⟩ := path.scheduled env (inc.rights c.permissions) (fun j i fit => inc.held _ (mul_inside bound j i fit)) tick m agree
    exact ⟨mem,.multiply walk,kept⟩
  | @append start mid out front tail _ _ first last =>
    obtain ⟨mn,head,agrees⟩ := first tick m agree
    obtain ⟨mt,rest,kept⟩ := last (tick+front.length) mn agrees
    exact ⟨mt,.append head rest,kept⟩

private theorem linked_schedule {I : Type} {family : Family I} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat}
    (fit : Subset small full) (walk : LinkedSchedule family small env tick s events t) :
    LinkedSchedule family full env tick s events t := by
  induction walk with
  | nil => exact .nil _ _
  | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest

private theorem affine_schedule {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat}
    (fit : Subset small full) (run : Crypto.BlsG2Affine.X86_64.ScheduledPath anchor small env tick s events t) :
    Crypto.BlsG2Affine.X86_64.ScheduledPath anchor full env tick s events t := by
  have localRun {tick : Nat} {s t : Cpu} {trace} (walk : ScheduledExecution
      Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions anchor.rip small env tick s trace t) :
      ScheduledExecution Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions
        anchor.rip full env tick s trace t := by
    induction walk with
    | nil => exact .nil _ _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _ _
  | localSegment first _ rest => exact .localSegment (localRun first) rest
  | call site off live fetch pc target grants _ rest =>
    exact .call site off live fetch pc target (permits_weaken fit grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (linked_schedule fit first) rest
  | square atPC first _ rest => exact .square atPC (linked_schedule fit first) rest
  | inverse first _ rest => exact .inverse (linked_schedule fit first) rest

private theorem wrapper_grants {base : Val} (c : Caller base) : Subset (clip c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

private theorem affine_grants {base : Val} (c : Caller base) : Subset (affineCall (clip c)).authority c.authority :=
  ⟨fun _ h => h.1.1, fun _ h => h.1.1, fun _ h => h.1.1⟩

private theorem neg_schedule {base : Val} (c : Caller base) {env : Environment wide} {tick : Nat} {s t : Cpu} {events}
    (h : BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions
      (Child.negX.base base) (clip c).authority env tick s events t) :
    BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions
      (Child.negX.base base) c.authority env tick s events t := by
  induction h with
  | nil => exact .nil _ _
  | step live fetch form seen grants _ rest =>
    exact .step live fetch form seen (permits_weaken (wrapper_grants c) grants) rest

theorem original {base : Val} (c : Caller base) {env : Environment wide}
    {s t : Cpu} {tick : Nat} {events} (run : Lifted (clip c) env tick s events t) :
    AmbientSchedule base c.authority env tick s events t := by
  induction run with
  | wrapper h => exact .wrapper (linked_schedule (wrapper_grants c) h)
  | affine h => exact .affine (affine_schedule (affine_grants c) h)
  | negate h => exact .negate (neg_schedule c h)
  | multiply h => exact .multiply (linked_schedule (wrapper_grants c) h)
  | append _ _ front back => exact .append front back

#print axioms original
#print axioms schedule
end Crypto.BlsPsi.X86_64.ADX.Cofactor
