import Proofs.BlsPsi2.X86ADXPairedTrace

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXSchedule : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

inductive Scheduled {base : Val} (c : Invocation base) (env : Environment (scope base c.cpu)) :
    Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s events t}
      (run : LinkedSchedule (Crypto.BlsPsi2.X86_64.ADX.wrapper base) c.authority env tick s events t) :
      Scheduled c env tick s events t
  | affine {tick s events t}
      (run : Crypto.BlsG2Affine.X86_64.ScheduledPath (affineCall c).cpu (affineCall c).authority env tick s events t) :
      Scheduled c env tick s events t
  | scale {tick s events t a} {r : AffineResult (affineCall c) a}
      (run : LinkedSchedule (Scale.family scaleAccelerated (Child.scale.base base)) (Scale.clipped (scaleCall r)) env tick s events t) :
      Scheduled c env tick s events t
  | negate {tick s events t entered}
      (run : Crypto.BlsFp2NegStandard.X86_64.ScheduledPath entered c.authority env tick s events t) :
      Scheduled c env tick s events t
  | append {tick s mid t first rest}
      (head : Scheduled c env tick s first mid)
      (tail : Scheduled c env (tick+first.length) mid rest t) :
      Scheduled c env tick s (first++rest) t

private abbrev Realized {base : Val} (c : Invocation base) (env : Environment (scope base c.cpu))
    (tick : Nat) (s : Cpu) (m : Mem) (t : Cpu) (events : List Event) :=
  ∃ out, Scheduled c env tick {s with mem := m} events {t with mem := out} ∧
    KeepsBorrowed (scope base c.cpu) t.mem.read out.read

private theorem join {base : Val} {c : Invocation base} {env : Environment (scope base c.cpu)}
    {tick : Nat} {s mid t : Cpu} {m : Mem} {head rest : List Event}
    (first : Realized c env tick s m mid head)
    (last : ∀ mr, KeepsBorrowed (scope base c.cpu) mid.mem.read mr.read →
      Realized c env (tick+head.length) mid mr t rest) :
    Realized c env tick s m t (head++rest) := by
  obtain ⟨mr,seen,same⟩ := first
  obtain ⟨out,later,held⟩ := last mr same
  exact ⟨out,.append seen later,held⟩

private theorem piece {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (wrapper base) c.authority s events t)
    (env : Environment (scope base c.cpu)) (tick : Nat) (m : Mem)
    (held : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    Realized c env tick s m t events := by
  have code (i : Unit) (j : Nat) (fits : j < byteLength ((wrapper base).bytes i)) :
      (scope base c.cpu).protected ((wrapper base).address i+BitVec.ofNat 64 j) :=
    .inl (.inl ⟨.wrapper,caller_region_contains_offset (Image.wrapper.extent c.cpu base) (c.valid .wrapper) j fits⟩)
  obtain ⟨out,walk,agree⟩ := run.scheduled env c.permissions code tick m held
  exact ⟨out,.wrapper walk,agree⟩

attribute [local irreducible] affineCPU scaleCPU scaledCPU selectedCPU negInput negOutput normalInput returnedInput finalCPU
  affineTrace scaleTrace selectedTrace negateTrace normalTailTrace in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem schedule_full {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {affineEvents scaleEvents : List Event} {route} (o : Outer c a r scaleEvents route)
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall c).cpu (affineCall c).authority (affineCall c).cpu affineEvents a)
    (env : Environment (scope base c.cpu)) (tick : Nat) (m : Mem)
    (held : KeepsBorrowed (scope base c.cpu) c.cpu.mem.read m.read) :
    ∃ out, Scheduled c env tick {c.cpu with mem := m}
      (fullTrace base c.cpu a affineEvents scaleEvents route.events) {finalCPU base a with mem := out} ∧
      KeepsBorrowed (scope base c.cpu) (finalCPU base a).mem.read out.read := by
  obtain ⟨entered,mid,enter,affine,held⟩ := schedule_affine path env tick m held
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
    apply join (piece o.scalePrep env _ _ h)
    intro _ h
    obtain ⟨out,walk,agree⟩ := scale_schedule r o.scale env _ _ h
    have scale : Realized c env _ (scaleCPU base a) _ (scaledCPU base a) scaleEvents :=
      ⟨out,.scale (r := r) walk,agree⟩
    apply join scale
    intro _ h
    apply join (piece o.selectX env _ _ h)
    intro _ h
    apply join (piece o.negPrep env _ _ h)
    intro _ h
    obtain ⟨out,walk,agree⟩ := neg_retire o.negEntry o.neg env _ _ h
    have neg : Realized c env _ (negInput base (scaledCPU base a)) _ (negOutput base (scaledCPU base a)) route.events :=
      ⟨out,.negate walk,agree⟩
    apply join neg
    intro _ h
    apply join (piece o.selectY env _ _ h)
    intro _ h
    have norm : LinkedReplay (wrapper base) c.authority (normalInput base (scaledCPU base a))
        (normalTailTrace (normalInput base (scaledCPU base a))) (returnedInput base a) := by
      rw [returnedInput]
      exact o.normal.path
    apply join (piece norm env _ _ h)
    intro _ h
    exact piece (outer_serial o).1 env _ _ h
  simpa only [Realized,fullTrace,List.append_assoc] using body

end Crypto.BlsPsi2.X86_64.ADX
