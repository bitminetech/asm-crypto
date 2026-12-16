import Proofs.BlsClearCofactor.X86Included
import Proofs.BlsPsi2.X86ADXAmbient

namespace Crypto.BlsPsi2.X86_64.ADX.Cofactor
local instance featureProfileX86ADXAmbient : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment byteView)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

set_option maxRecDepth 17500
set_option maxHeartbeats 6500000

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsClearCofactor.X86_64 (Included)
variable {wide : BorrowScope}

inductive Lifted {base : Val} (c : Invocation base) (env : Environment wide) :
    Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s events t}
      (run : LinkedSchedule (Crypto.BlsPsi2.X86_64.ADX.wrapper base) c.authority env tick s events t) :
      Lifted c env tick s events t
  | affine {tick s events t}
      (run : Crypto.BlsG2Affine.X86_64.ScheduledPath (affineCall c).cpu (affineCall c).authority env tick s events t) :
      Lifted c env tick s events t
  | scale {tick s events t a} {r : AffineResult (affineCall c) a}
      (run : LinkedSchedule (Scale.family scaleAccelerated (Child.scale.base base)) (Scale.clipped (scaleCall r)) env tick s events t) :
      Lifted c env tick s events t
  | negate {tick s events t entered}
      (run : Crypto.BlsFp2NegStandard.X86_64.ScheduledPath entered c.authority env tick s events t) :
      Lifted c env tick s events t
  | append {tick s mid t first rest}
      (head : Lifted c env tick s first mid)
      (tail : Lifted c env (tick+first.length) mid rest t) :
      Lifted c env tick s (first++rest) t

private abbrev Realized {base : Val} (c : Invocation base) (env : Environment wide)
    (tick : Nat) (s : Cpu) (m : Mem) (t : Cpu) (events : List Event) :=
  ∃ out, Lifted c env tick {s with mem := m} events {t with mem := out} ∧
    KeepsBorrowed wide t.mem.read out.read

private theorem join {base : Val} {c : Invocation base} {env : Environment wide}
    {tick : Nat} {s mid t : Cpu} {m : Mem} {head rest : List Event}
    (first : Realized c env tick s m mid head)
    (last : ∀ mr, KeepsBorrowed wide mid.mem.read mr.read →
      Realized c env (tick+head.length) mid mr t rest) :
    Realized c env tick s m t (head++rest) := by
  obtain ⟨mr,seen,same⟩ := first
  obtain ⟨out,later,held⟩ := last mr same
  exact ⟨out,.append seen later,held⟩

private theorem schedule_affine {base : Val} {c : Invocation base} {s : Cpu} {events : List Event}
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall c).cpu (affineCall c).authority
      (affineCall c).cpu events s)
    (inc : Included (scope base c.cpu) wide) (env : Environment wide) (tick : Nat) (m : Mem)
    (agree : KeepsBorrowed wide c.cpu.mem.read m.read) :
    ∃ middle final,
      LinkedSchedule (wrapper base) c.authority env tick {c.cpu with mem := m} (affineTrace c.cpu)
        {(affineCall c).cpu with mem := middle} ∧
      Crypto.BlsG2Affine.X86_64.ScheduledPath (affineCall c).cpu (affineCall c).authority env
        (tick+(affineTrace c.cpu).length) {(affineCall c).cpu with mem := middle} events {s with mem := final} ∧
      KeepsBorrowed wide s.mem.read final.read := by
  have text (i : Unit) (j : Nat) (hj : j < byteLength ((wrapper base).bytes i)) :
      (scope base c.cpu).protected ((wrapper base).address i+BitVec.ofNat 64 j) := by
    have h := caller_region_contains_offset (Image.wrapper.extent c.cpu base) (c.valid .wrapper) j hj
    exact .inl (.inl ⟨.wrapper,h⟩)
  obtain ⟨middle,head,congr⟩ := (through_affine_setup c).scheduled env (inc.rights c.permissions) (fun i j fit => inc.held _ (text i j fit)) tick m agree
  obtain ⟨final,nested,related⟩ := path.scheduled env (inc.rights (affine_under_parent c)) ⟨fun i j fit => inc.held _ ((affine_image_parent c).code i j fit)⟩
    (tick+(affineTrace c.cpu).length) middle congr
  exact ⟨middle,final,head,nested,related⟩

private theorem scale_schedule {base : Val} {c : Invocation base} {s out : Cpu} {seen : List Event}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (path : ScalePath (scaleCall prior) seen out)
    (inc : Included (scope base c.cpu) wide) (env : Environment wide) (tick : Nat) (m : Mem)
    (agree : KeepsBorrowed wide (scaleCall prior).cpu.mem.read m.read) :
    ∃ finish, LinkedSchedule (Scale.family scaleAccelerated (Child.scale.base base))
      (Scale.clipped (scaleCall prior)) env tick {(scaleCall prior).cpu with mem := m} seen {out with mem := finish} ∧
      KeepsBorrowed wide out.mem.read finish.read := by
  have held (i : Scale.ImageId) (j : Nat) (fits : j < byteLength ((Scale.family scaleAccelerated (Child.scale.base base)).bytes i)) :
      (scope base c.cpu).protected ((Scale.family scaleAccelerated (Child.scale.base base)).address i + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨.scale i, caller_region_contains_offset _ (c.valid (.scale i)) j fits⟩)
  exact path.scheduled env (inc.rights (scale_under_parent prior)) (fun i j fit => inc.held _ (held i j fit)) tick m agree

private theorem neg_retire {base : Val} {c : Invocation base} {prior s t : Cpu} {route}
    (e : NegEntry c prior s) (result : NegResult c s t route)
    (inc : Included (scope base c.cpu) wide) (env : Environment wide) (tick : Nat) (m : Mem)
    (agree : KeepsBorrowed wide s.mem.read m.read) :
    ∃ finish, Crypto.BlsFp2NegStandard.X86_64.ScheduledPath s c.authority env tick
      {s with mem := m} route.events {t with mem := finish} ∧ KeepsBorrowed wide t.mem.read finish.read := by
  have held : Crypto.BlsFp2NegStandard.X86_64.ImageBorrow s (scope base c.cpu) := by
    refine ⟨fun i off limit => ?_⟩
    rw [neg_image_address (origin := c.cpu) e.pc]
    exact .inl (.inl ⟨.negate i,caller_region_contains_offset _ (c.valid (.negate i)) off limit⟩)
  exact result.path.scheduled env (inc.rights c.permissions) ⟨fun i j fit => inc.held _ (held.code i j fit)⟩ tick m agree

private theorem piece {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (wrapper base) c.authority s events t)
    (inc : Included (scope base c.cpu) wide) (env : Environment wide) (tick : Nat) (m : Mem)
    (held : KeepsBorrowed wide s.mem.read m.read) :
    Realized c env tick s m t events := by
  have code (i : Unit) (j : Nat) (fits : j < byteLength ((wrapper base).bytes i)) :
      (scope base c.cpu).protected ((wrapper base).address i+BitVec.ofNat 64 j) :=
    .inl (.inl ⟨.wrapper,caller_region_contains_offset (Image.wrapper.extent c.cpu base) (c.valid .wrapper) j fits⟩)
  obtain ⟨out,walk,agree⟩ := run.scheduled env (inc.rights c.permissions) (fun i j fit => inc.held _ (code i j fit)) tick m held
  exact ⟨out,.wrapper walk,agree⟩

attribute [local irreducible] affineCPU scaleCPU scaledCPU selectedCPU negInput negOutput normalInput returnedInput finalCPU
  affineTrace scaleTrace selectedTrace negateTrace normalTailTrace in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem schedule_full {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {affineEvents scaleEvents : List Event} {route} (o : Outer c a r scaleEvents route)
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall c).cpu (affineCall c).authority (affineCall c).cpu affineEvents a)
    (inc : Included (scope base c.cpu) wide) (env : Environment wide) (tick : Nat) (m : Mem)
    (held : KeepsBorrowed wide c.cpu.mem.read m.read) :
    ∃ out, Lifted c env tick {c.cpu with mem := m}
      (fullTrace base c.cpu a affineEvents scaleEvents route.events) {finalCPU base a with mem := out} ∧
      KeepsBorrowed wide (finalCPU base a).mem.read out.read := by
  obtain ⟨entered,mid,enter,affine,held⟩ := schedule_affine path inc env tick m held
  have head : Realized c env tick c.cpu m a (affineTrace c.cpu++affineEvents) :=
    ⟨mid,.append (.wrapper enter) (.affine affine),held⟩
  have body : Realized c env tick c.cpu m (finalCPU base a)
      ((affineTrace c.cpu ++ affineEvents) ++
        (scaleTrace a ++
        (scaleEvents ++
        (selectedTrace false (scaledCPU base a) ++
        (negateTrace (selectedCPU false (scaledCPU base a)) ++
        (route.events ++
        (selectedTrace true (negOutput base (scaledCPU base a)) ++
        (normalTailTrace (normalInput base (scaledCPU base a)) ++
        (localTrace leave (returnedInput base a)))))))))) := by
    apply join head
    intro _ h
    apply join (piece o.scalePrep inc env _ _ h)
    intro _ h
    obtain ⟨out,walk,agree⟩ := scale_schedule r o.scale inc env _ _ h
    have scale : Realized c env _ (scaleCPU base a) _ (scaledCPU base a) scaleEvents :=
      ⟨out,.scale (r := r) walk,agree⟩
    apply join scale
    intro _ h
    apply join (piece o.selectX inc env _ _ h)
    intro _ h
    apply join (piece o.negPrep inc env _ _ h)
    intro _ h
    obtain ⟨out,walk,agree⟩ := neg_retire o.negEntry o.neg inc env _ _ h
    have neg : Realized c env _ (negInput base (scaledCPU base a)) _ (negOutput base (scaledCPU base a)) route.events :=
      ⟨out,.negate walk,agree⟩
    apply join neg
    intro _ h
    apply join (piece o.selectY inc env _ _ h)
    intro _ h
    have norm : LinkedReplay (wrapper base) c.authority (normalInput base (scaledCPU base a))
        (normalTailTrace (normalInput base (scaledCPU base a))) (returnedInput base a) := by
      rw [returnedInput]
      exact o.normal.path
    apply join (piece norm inc env _ _ h)
    intro _ h
    exact piece (outer_serial o).1 inc env _ _ h
  simpa only [Realized,fullTrace,List.append_assoc] using body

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

theorem original {base : Val} (c : Caller base) {env : Environment wide}
    {s t : Cpu} {tick : Nat} {events} (run : Lifted (clip c) env tick s events t) :
    AmbientSchedule base c.authority env tick s events t := by
  induction run with
  | wrapper h => exact .wrapper (linked_schedule (wrapper_grants c) h)
  | affine h => exact .affine (affine_schedule (affine_grants c) h)
  | @scale _ _ _ _ _ r h => exact .scale (linked_schedule (scale_grants c r) h)
  | negate h => exact .negate (negate_schedule (wrapper_grants c) h)
  | append _ _ front back => exact .append front back

#print axioms original
#print axioms schedule_full
end Crypto.BlsPsi2.X86_64.ADX.Cofactor
