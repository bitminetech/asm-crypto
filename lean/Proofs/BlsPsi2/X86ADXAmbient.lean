import Proofs.BlsPsi2.X86ADXSchedule

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXAmbient : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment byteView)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

set_option maxRecDepth 17500
set_option maxHeartbeats 6500000

inductive Native (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | wrapper {s t events} (run : LinkedReplay (Crypto.BlsPsi2.X86_64.ADX.wrapper base) authority s events t) :
      Native base authority s events t
  | affine {anchor s t events} (run : Crypto.BlsG2Affine.X86_64.Path anchor authority s events t) :
      Native base authority s events t
  | scale {s t events} (run : LinkedReplay (Scale.family scaleAccelerated (Child.scale.base base)) authority s events t) :
      Native base authority s events t
  | negate {anchor s t events} (run : Crypto.BlsFp2NegStandard.X86_64.Path anchor authority s events t) :
      Native base authority s events t
  | append {s m t first rest} (head : Native base authority s first m)
      (tail : Native base authority m rest t) : Native base authority s (first ++ rest) t

inductive AmbientSchedule (base : Val) (authority : Authority) {sc : BorrowScope} (env : Environment sc) :
    Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s t events} (run : LinkedSchedule (Crypto.BlsPsi2.X86_64.ADX.wrapper base) authority env tick s events t) :
      AmbientSchedule base authority env tick s events t
  | affine {anchor tick s t events}
      (run : Crypto.BlsG2Affine.X86_64.ScheduledPath anchor authority env tick s events t) :
      AmbientSchedule base authority env tick s events t
  | scale {tick s t events}
      (run : LinkedSchedule (Scale.family scaleAccelerated (Child.scale.base base)) authority env tick s events t) :
      AmbientSchedule base authority env tick s events t
  | negate {anchor tick s t events}
      (run : Crypto.BlsFp2NegStandard.X86_64.ScheduledPath anchor authority env tick s events t) :
      AmbientSchedule base authority env tick s events t
  | append {tick s m t first rest}
      (head : AmbientSchedule base authority env tick s first m)
      (tail : AmbientSchedule base authority env (tick+first.length) m rest t) :
      AmbientSchedule base authority env tick s (first ++ rest) t

def Caller.Environment {base : Val} (c : Caller base) := Crypto.X86_64.Environment (scope base c.cpu)

def AmbientScheduled {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  AmbientSchedule base c.authority env 0 c.cpu events out ∧
  ∃ serial, Native base c.authority c.cpu events serial ∧
    readState (byteView serial.mem) (c.cpu.regs.get .rdi) = reference (originalPoint c.cpu) ∧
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

private theorem negate_path {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    (fit : Subset small full) (run : Crypto.BlsFp2NegStandard.X86_64.Path anchor small s events t) :
    Crypto.BlsFp2NegStandard.X86_64.Path anchor full s events t := by
  have segment {i : Crypto.BlsFp2NegStandard.X86_64.Image} {s t : Cpu} {ops trace}
      (r : Replay i.decoder i.bytes (i.address anchor) small s ops trace t) :
      Replay i.decoder i.bytes (i.address anchor) full s ops trace t := by
    induction r with
    | nil => exact .nil _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _
  | segment i head _ tail => exact .segment i (segment head) tail
  | call hi live fetch pc target grants _ tail => exact .call hi live fetch pc target (permits_weaken fit grants) tail

private theorem negate_schedule {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat}
    (fit : Subset small full) (run : Crypto.BlsFp2NegStandard.X86_64.ScheduledPath anchor small env tick s events t) :
    Crypto.BlsFp2NegStandard.X86_64.ScheduledPath anchor full env tick s events t := by
  have segment {i : Crypto.BlsFp2NegStandard.X86_64.Image} {tick : Nat} {s t : Cpu} {trace}
      (r : ScheduledExecution i.decoder i.bytes (i.address anchor) small env tick s trace t) :
      ScheduledExecution i.decoder i.bytes (i.address anchor) full env tick s trace t := by
    induction r with
    | nil => exact .nil _ _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _ _
  | segment i head _ tail => exact .segment i (segment head) tail
  | call hi live fetch pc target grants _ tail => exact .call hi live fetch pc target (permits_weaken fit grants) tail

private theorem wrapper_grants {base : Val} (c : Caller base) : Subset (clip c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

private theorem affine_grants {base : Val} (c : Caller base) : Subset (affineCall (clip c)).authority c.authority :=
  ⟨fun _ h => h.1.1, fun _ h => h.1.1, fun _ h => h.1.1⟩

private theorem scale_grants {base : Val} (c : Caller base) {a : Cpu} (r : AffineResult (affineCall (clip c)) a) :
    Subset (Scale.clipped (scaleCall r)) c.authority :=
  ⟨fun _ h => h.1.1, fun _ h => h.1.1, fun _ h => h.1.1⟩

theorem schedule_original {base : Val} (c : Caller base) {env : c.Environment}
    {s t : Cpu} {tick : Nat} {events} (run : Scheduled (clip c) env tick s events t) :
    AmbientSchedule base c.authority env tick s events t := by
  induction run with
  | wrapper h => exact .wrapper (linked_schedule (wrapper_grants c) h)
  | affine h => exact .affine (affine_schedule (affine_grants c) h)
  | @scale _ _ _ _ _ r h => exact .scale (linked_schedule (scale_grants c r) h)
  | negate h => exact .negate (negate_schedule (wrapper_grants c) h)
  | append _ _ front back => exact .append front back

attribute [local irreducible] affineCPU scaleCPU scaledCPU selectedCPU negInput negOutput normalInput returnedInput finalCPU
  affineTrace scaleTrace selectedTrace negateTrace normalTailTrace in
theorem serial_original {base : Val} (c : Caller base) {a : Cpu} {r : AffineResult (affineCall (clip c)) a}
    {affineEvents scaleEvents : List Event} {route}
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall (clip c)).cpu (affineCall (clip c)).authority
      (affineCall (clip c)).cpu affineEvents a)
    (o : Outer (clip c) a r scaleEvents route) :
    Native base c.authority c.cpu (fullTrace base c.cpu a affineEvents scaleEvents route.events) (finalCPU base a) := by
  let grants := wrapper_grants c
  have enter := Native.wrapper (linked_replay grants (through_affine_setup (clip c)))
  have start : (affineCall (clip c)).cpu = affineCPU base c.cpu := rfl
  have affine : Native base c.authority (affineCPU base c.cpu) affineEvents a :=
    .affine (start ▸ affine_path (affine_grants c) path)
  have scaleSetup := Native.wrapper (linked_replay grants o.scalePrep)
  have scale := Native.scale (linked_replay (scale_grants c r) o.scale)
  have x := Native.wrapper (linked_replay grants o.selectX)
  have negSetup := Native.wrapper (linked_replay grants o.negPrep)
  have neg := Native.negate (base := base) (negate_path grants o.neg.path)
  have y := Native.wrapper (linked_replay grants o.selectY)
  have norm : LinkedReplay (wrapper base) (clip c).authority (normalInput base (scaledCPU base a))
      (normalTailTrace (normalInput base (scaledCPU base a))) (returnedInput base a) := by
    rw [returnedInput]
    exact o.normal.path
  have normal := Native.wrapper (linked_replay grants norm)
  have leave := Native.wrapper (linked_replay grants (outer_serial o).1)
  have run := enter.append (affine.append (scaleSetup.append (scale.append (x.append
    (negSetup.append (neg.append (y.append (normal.append leave))))))))
  simpa only [fullTrace, List.append_assoc] using run

end Crypto.BlsPsi2.X86_64.ADX
