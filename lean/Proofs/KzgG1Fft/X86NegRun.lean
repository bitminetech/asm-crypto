import Proofs.KzgG1Fft.X86NegEntry

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.BlsG1Neg.X86Profiles
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)

namespace Session.Neg
variable {w : Session} {s t : Cpu} {b : Bool} {c : Cursor}
variable {addr : Address} {es fs : Events}
variable {adx : Bool}
variable {i j : Crypto.BlsG1Neg.X86Profiles.Caller adx addr}

def cost : Nat := 200

def trace (i : Crypto.BlsG1Neg.X86Profiles.Caller adx addr) (a u d : Events) := a ++ [Crypto.BlsG1Neg.X86Profiles.callEvent adx i.cpu] ++ u ++ d

def Route (i : Crypto.BlsG1Neg.X86Profiles.Caller adx addr) (es : Events) (t : Cpu) :=
  ∃ a u d, Crypto.BlsG1Neg.X86Profiles.Path (restrict i) a u d ∧ es = trace i a u d ∧ t = Crypto.BlsG1Neg.X86Profiles.complete adx i.cpu

structure Serial (i : Crypto.BlsG1Neg.X86Profiles.Caller adx addr) (es : Events) (t : Cpu) : Prop where
  path : Route i es t
  kept : Kept i.cpu t
  value : Crypto.BlsG1Neg.Result (readPoint (view i.cpu) (xSource i.cpu)) (readPoint (view t) (xDestination i.cpu))
  outside : ∀ p, ¬(frameRegion i.cpu).Contains p → ¬(wholePoint (xDestination i.cpu)).Contains p →
    (view t).cells p = (view i.cpu).cells p

theorem Route.length (h : Route i es t) : es.length ≤ cost := by
  obtain ⟨a,u,d,path,rfl,rfl⟩ := h
  simp only [trace,List.length_append,List.length_singleton,path.enter.event_count,path.child.event_count,
    path.finish.event_count]
  decide +kernel

theorem Route.public (h : Route i es s) (g : Route j fs t) (same : Crypto.BlsG1Neg.X86Profiles.SamePublic (restrict i) (restrict j)) : es = fs := by
  obtain ⟨_,_,_,p,rfl,_⟩ := h
  obtain ⟨_,_,_,q,rfl,_⟩ := g
  exact Crypto.BlsG1Neg.X86Profiles.paired _ _ same p q

theorem retained (r : Crypto.BlsG1Neg.X86Profiles.Result i t) : Kept i.cpu t :=
  ⟨r.live,r.returns,r.stack,
    r.saved 0,r.saved 1,r.saved 2,r.saved 4,r.saved 5,r.saved 3⟩

theorem value (r : Crypto.BlsG1Neg.X86Profiles.Result i t) :
    Crypto.BlsG1Neg.Result (readPoint (view i.cpu) (xSource i.cpu)) (readPoint (view t) (xDestination i.cpu)) := by
  rw [← point,← point]
  exact r.reference

theorem run (i : Crypto.BlsG1Neg.X86Profiles.Caller adx addr) : ∃ t es, Serial i es t := by
  obtain ⟨a,u,d,p⟩ := (restrict i).nativePath
  have result : Crypto.BlsG1Neg.X86Profiles.Result (restrict i).toCaller (Crypto.BlsG1Neg.X86Profiles.complete adx i.cpu) := (restrict i).serialResult
  refine ⟨_,_,⟨a,u,d,p,rfl,rfl⟩,retained (i := (restrict i).toCaller) result,value (i := (restrict i).toCaller) result,?_⟩
  intro q hf ho
  have e := p.actual.keeps_unwritable q (fun hit => hit.2.elim ho hf)
  exact congrArg (fun v : BitVec 8 => (Arm64.Memory.ofFn (fun _ => v)).cells q) e

#print axioms run
#print axioms Route.public
end Session.Neg

end Crypto.Kzg.G1Fft.X86_64
