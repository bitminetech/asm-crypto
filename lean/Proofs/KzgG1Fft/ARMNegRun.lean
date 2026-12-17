import Proofs.KzgG1Fft.ARMNegEntry

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.BlsG1Neg.ARM64Actual
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Poly1305.ARM64 (routineImage)

end Crypto.Kzg.G1Fft.ARM64

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (Word replay_observes)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
theorem pair_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List InstructionObservation} (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ [instructionObservation call (prepared a.cpu)] ++ a₁ ++ a₂ =
      b₀ ++ [instructionObservation call (prepared b.cpu)] ++ b₁ ++ b₂ := by
  obtain ⟨stack, source, destination, link⟩ := same
  have pa := prefix_effect a.cpu a.prefixGrants
  have pb := prefix_effect b.cpu b.prefixGrants
  have ca := call_outcome base a.cpu a.pc a.prefixGrants
  have cb := call_outcome base b.cpu b.pc b.prefixGrants
  have head : a₀ = b₀ := by
    rw [replay_observes left.first, replay_observes right.first, prefix_events a, prefix_events b,
      stack, source, destination]
  have body : a₁ = b₁ := by
    apply Crypto.BlsFpNeg.ARM64.Standard.Actual.public_trace (base := childBase base) left.middle right.middle
    refine ⟨ca.pc.trans cb.pc.symm, ca.stack.trans ((congrArg (fun sp => sp - 96#64) stack).trans cb.stack.symm), ?_⟩
    intro r member
    simp [Crypto.BlsFpNeg.ARM64.StandardTrace.publicArgsFor] at member
    rcases member with rfl | rfl | rfl
    · exact ca.source.trans ((congrArg (fun sp => sp - 96#64) stack).trans cb.source.symm)
    · exact ca.destination.trans ((congrArg (fun p => p + 48#64) destination).trans cb.destination.symm)
    · exact ca.link.trans cb.link.symm
  have edge : instructionObservation call (prepared a.cpu) = instructionObservation call (prepared b.cpu) :=
    call_observation_public _ (pa.pc.trans ((congrArg (fun pc => pc + 132#64) (a.pc.trans b.pc.symm)).trans pb.pc.symm))
      (pa.stack.trans ((congrArg (fun sp => sp - 96#64) stack).trans pb.stack.symm))
  have tail : a₂ = b₂ := by
    rw [replay_observes left.last, replay_observes right.last, suffix_events a, suffix_events b, stack, link]
  rw [head, body, edge, tail]

end Crypto.BlsG1Neg.ARM64Actual

namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.BlsG1Neg.ARM64Actual
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Poly1305.ARM64 (routineImage)
namespace Session.Neg
variable {w : Session} {s t : State} {b : Bool} {c : Cursor}
variable {addr : Address} {es fs : Events}
variable {i j : Crypto.BlsG1Neg.ARM64Actual.Invocation addr}

def cost : Nat := 80

def trace (i : Crypto.BlsG1Neg.ARM64Actual.Invocation addr) (a u d : Events) := a ++ [Crypto.ARM64.Imported.instructionObservation Crypto.BlsG1Neg.ARM64Actual.call (Crypto.BlsG1Neg.ARM64Actual.prepared i.cpu)] ++ u ++ d

def Route (i : Crypto.BlsG1Neg.ARM64Actual.Invocation addr) (es : Events) (t : State) :=
  ∃ a u d, Crypto.BlsG1Neg.ARM64Actual.Path i a u d ∧ es = trace i a u d ∧ t = Crypto.BlsG1Neg.ARM64Actual.complete i.cpu

structure Serial (i : Crypto.BlsG1Neg.ARM64Actual.Invocation addr) (es : Events) (t : State) : Prop where
  path : Route i es t
  kept : Kept i.cpu t
  value : Crypto.BlsG1Neg.Result (readPoint (view i.cpu) (i.cpu.readReg64 .x0)) (readPoint (view t) (i.cpu.readReg64 .x1))
  outside : ∀ p, ¬(frameRegion i.cpu).Contains p → ¬(wholePoint (i.cpu.readReg64 .x1)).Contains p →
    (view t).cells p = (view i.cpu).cells p

theorem Route.length (h : Route i es t) : es.length ≤ cost := by
  obtain ⟨a,u,d,path,rfl,rfl⟩ := h
  exact trace_bound path

theorem Route.public (h : Route i es s) (g : Route j fs t) (same : Crypto.BlsG1Neg.ARM64Actual.SamePublic i j) : es = fs := by
  obtain ⟨_,_,_,p,rfl,_⟩ := h
  obtain ⟨_,_,_,q,rfl,_⟩ := g
  exact Crypto.BlsG1Neg.ARM64Actual.pair_trace same p q

theorem retained (r : Crypto.BlsG1Neg.ARM64Actual.Result i t) : Kept i.cpu t :=
  ⟨r.live,r.returns,r.stack,
    r.saved 2,r.saved 3,r.saved 4,r.saved 6,r.saved 7,r.saved 8,r.saved 5,r.saved 9,r.saved 10⟩

theorem value (r : Crypto.BlsG1Neg.ARM64Actual.Result i t) :
    Crypto.BlsG1Neg.Result (readPoint (view i.cpu) (i.cpu.readReg64 .x0)) (readPoint (view t) (i.cpu.readReg64 .x1)) := by
  rw [← point,← point]
  exact r.value

theorem run (i : Crypto.BlsG1Neg.ARM64Actual.Invocation addr) : ∃ t es, Serial i es t := by
  obtain ⟨a,u,d,p⟩ := actual_path i
  have result : Crypto.BlsG1Neg.ARM64Actual.Result i (Crypto.BlsG1Neg.ARM64Actual.complete i.cpu) := serial_result i
  refine ⟨_,_,⟨a,u,d,p,rfl,rfl⟩,retained result,value result,?_⟩
  intro q hf ho
  exact i.serialFrame q (fun h => h.elim ho hf)

#print axioms run
#print axioms Route.public
end Session.Neg

end Crypto.Kzg.G1Fft.ARM64
