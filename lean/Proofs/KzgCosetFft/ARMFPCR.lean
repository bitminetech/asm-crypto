import Proofs.KzgCosetFft.ARMEqual

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

private abbrev FramedPhase {base : Word} {s : State} (env : Environment base s)
    (fpcr : BitVec 32) (tick : Nat) (before : State) (events : List InstructionObservation) (after : State) :=
  FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩


inductive FramedWrap {base : Word} {s : State} (env : Environment base s) (fpcr : BitVec 32) :
    Nat → State → Trace → State → Prop where
  | one {n u e v} (run : FramedPhase env fpcr n u e v) : FramedWrap env fpcr n u e v
  | join {n u e v f w} (first : FramedWrap env fpcr n u e v) (second : FramedWrap env fpcr (n + e.length) v f w) :
      FramedWrap env fpcr n u (e ++ f) w

theorem Wrap.framed {base : Word} {s : State} {env : Environment base s} {n : Nat} {u v : State} {e : Trace}
    (run : Wrap env n u e v) (fpcr : BitVec 32) : FramedWrap env fpcr n u e v := by
  induction run with
  | one step => exact .one (Crypto.Kzg.FrPow.ARM64.lift_schedule step.path _)
  | join _ _ left right => exact .join left right

theorem execution_framed {base : Word} {a : Call base} {env : Ambient a}
    {trace : Trace} {out : State} (run : specification.scheduled a env trace out) :
    ∃ (u x v y : State) (l r : Trace), trace = joined base a.cpu l r ∧
      FramedWrap env.memory env.fpcr 0 a.cpu (initialTrace base a.cpu) u ∧
      Native env.memory env.fpcr (initialTrace base a.cpu).length u (!backward a.cpu) l x ∧
      FramedWrap env.memory env.fpcr (middleTick base a.cpu l) x (secondTrace base a.cpu) v ∧
      Native env.memory env.fpcr (secondTick base a.cpu l) v (backward a.cpu) r y ∧
      FramedWrap env.memory env.fpcr (secondTick base a.cpu l + r.length) y (finalTrace base a.cpu) out := by
  change Scheduled a env trace out at run
  cases run with
  | phases first one mid two last =>
    exact ⟨_,_,_,_,_,_,rfl,first.framed _,one,mid.framed _,two,last.framed _⟩

#print axioms execution_framed
end Crypto.Kzg.CosetFft.ARM64
