import Proofs.BlsPsi.X86ADXBound

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment byteView)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.BlsPsi2 (readState)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

inductive AmbientNative (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | wrapper {s t events} :
      LinkedReplay (wrapper base) authority s events t → AmbientNative base authority s events t
  | affine {anchor s t events} :
      Crypto.BlsG2Affine.X86_64.Path anchor authority s events t → AmbientNative base authority s events t
  | negate {s t events} :
      Neg.Replay BlsFpNeg.StandardImage.x86Instructions (Child.negX.base base) authority s Neg.program events t →
      AmbientNative base authority s events t
  | multiply {s t events} : Mul.Path s authority s events t → AmbientNative base authority s events t
  | append {s m t first rest} : AmbientNative base authority s first m →
      AmbientNative base authority m rest t → AmbientNative base authority s (first ++ rest) t

inductive AmbientSchedule (base : Val) (authority : Authority) {sc : BorrowScope} (env : Environment sc) :
    Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s t events} :
      LinkedSchedule (wrapper base) authority env tick s events t →
      AmbientSchedule base authority env tick s events t
  | affine {anchor tick s t events} :
      Crypto.BlsG2Affine.X86_64.ScheduledPath anchor authority env tick s events t →
      AmbientSchedule base authority env tick s events t
  | negate {tick s t events} :
      BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions
        (Child.negX.base base) authority env tick s events t → AmbientSchedule base authority env tick s events t
  | multiply {origin : Cpu} {tick s t events} :
      LinkedSchedule (BlsFp2MulStandard.X86_64.family profileHasADX origin.rip) authority env tick s events t →
      AmbientSchedule base authority env tick s events t
  | append {tick s m t first rest} : AmbientSchedule base authority env tick s first m →
      AmbientSchedule base authority env (tick+first.length) m rest t →
      AmbientSchedule base authority env tick s (first ++ rest) t

def Caller.Environment {base : Val} (c : Caller base) := Crypto.X86_64.Environment (scope base c.cpu)

def AmbientScheduled {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  AmbientSchedule base c.authority env 0 c.cpu events out ∧
  ∃ serial, AmbientNative base c.authority c.cpu events serial ∧
    readState (byteView serial.mem) (resultArea c.cpu).base = reference (originalPoint c.cpu) ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

private theorem linked_replay {I : Type} {family : Family I} {small full : Authority} {s t : Cpu} {events}
    (fit : Subset small full) (walk : LinkedReplay family small s events t) :
    LinkedReplay family full s events t := by
  induction walk with
  | nil => exact .nil _
  | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest

private theorem linked_schedule {I : Type} {family : Family I} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat}
    (fit : Subset small full) (walk : LinkedSchedule family small env tick s events t) :
    LinkedSchedule family full env tick s events t := by
  induction walk with
  | nil => exact .nil _ _
  | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest

private theorem affine_path {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    (fit : Subset small full) (run : Crypto.BlsG2Affine.X86_64.Path anchor small s events t) :
    Crypto.BlsG2Affine.X86_64.Path anchor full s events t := by
  have localRun {s t : Cpu} {ops trace} (walk : Replay Crypto.BlsG2Affine.X86_64.decoder
      Crypto.BlsG2Affine.x86Instructions anchor.rip small s ops trace t) :
      Replay Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions anchor.rip full s ops trace t := by
    induction walk with
    | nil => exact .nil _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _
  | localSegment first _ rest => exact .localSegment (localRun first) rest
  | call site off live fetch pc target grants _ rest => exact .call site off live fetch pc target (permits_weaken fit grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (linked_replay fit first) rest
  | square atPC first _ rest => exact .square atPC (linked_replay fit first) rest
  | inverse first _ rest => exact .inverse (linked_replay fit first) rest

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

private theorem neg_native {base : Val} (c : Caller base) {s t : Cpu} {ops events}
    (h : Neg.Replay BlsFpNeg.StandardImage.x86Instructions (Child.negX.base base) (clip c).authority s ops events t) :
    Neg.Replay BlsFpNeg.StandardImage.x86Instructions (Child.negX.base base) c.authority s ops events t := by
  induction h with
  | nil => exact .nil _
  | step live fetch form seen grants _ rest =>
    exact .step live fetch form seen (permits_weaken (wrapper_grants c) grants) rest

private theorem neg_schedule {base : Val} (c : Caller base) {env : c.Environment} {tick : Nat} {s t : Cpu} {events}
    (h : BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions
      (Child.negX.base base) (clip c).authority env tick s events t) :
    BlsFpNeg.X86_64.Standard.ActualRules.ScheduledExecution BlsFpNeg.StandardImage.x86Instructions
      (Child.negX.base base) c.authority env tick s events t := by
  induction h with
  | nil => exact .nil _ _
  | step live fetch form seen grants _ rest =>
    exact .step live fetch form seen (permits_weaken (wrapper_grants c) grants) rest

theorem schedule_original {base : Val} (c : Caller base) {env : c.Environment}
    {s t : Cpu} {tick : Nat} {events} (run : Scheduled (clip c) env tick s events t) :
    AmbientSchedule base c.authority env tick s events t := by
  induction run with
  | wrapper h => exact .wrapper (linked_schedule (wrapper_grants c) h)
  | affine h => exact .affine (affine_schedule (affine_grants c) h)
  | negate h => exact .negate (neg_schedule c h)
  | multiply h => exact .multiply (linked_schedule (wrapper_grants c) h)
  | append _ _ front back => exact .append front back

theorem serial_original {base : Val} (c : Caller base)
    {s t : Cpu} {events} (run : Native (clip c) s events t) : AmbientNative base c.authority s events t := by
  induction run with
  | wrapper h => exact .wrapper (linked_replay (wrapper_grants c) h)
  | affine h => exact .affine (affine_path (affine_grants c) h)
  | negate h => exact .negate (neg_native c h)
  | multiply _ h => exact .multiply (BlsFp2MulStandard.X86_64.widen_serial (wrapper_grants c) h)
  | append _ _ front back => exact .append front back

end Crypto.BlsPsi.X86_64.ADX
