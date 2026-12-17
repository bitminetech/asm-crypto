import Proofs.KzgG1Lincomb.ARMCanonical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.Kzg.FrCanonical.ARM64
open Crypto.Kzg.BatchInverse (Scratch residue write_of_perm exec_of_perm)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.ARM64.Imported (instructionObservation caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)

namespace Session.Canonical
variable {base : Address} {s t : State} {es fs : Events}
variable {i j : Crypto.Kzg.FrCanonical.ARM64.Invocation base} {w : Session} {b : Bool} {c : Cursor}

def cost := 241

def trace (i : Crypto.Kzg.FrCanonical.ARM64.Invocation base) (a u d : Events) := a ++ [instructionObservation Crypto.Kzg.FrCanonical.ARM64.call (Crypto.Kzg.FrCanonical.ARM64.entered i.cpu)] ++ u ++ d

def Route (i : Crypto.Kzg.FrCanonical.ARM64.Invocation base) (es : Events) (t : State) :=
  ∃ a u d, Crypto.Kzg.FrCanonical.ARM64.Path i a u d ∧ es = trace i a u d ∧ t = Crypto.Kzg.FrCanonical.ARM64.finished i.cpu

structure Serial (i : Crypto.Kzg.FrCanonical.ARM64.Invocation base) (es : Events) (t : State) : Prop where
  path : Route i es t
  kept : Kept i.cpu t
  bytes : toLE 32 (residue (view t) (outputRegion i.cpu).base) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue (view i.cpu) (inputRegion i.cpu).base))
  outside : ∀ p, ¬(stackRegion i.cpu).Contains p → ¬(outputRegion i.cpu).Contains p →
    (view t).cells p = (view i.cpu).cells p

theorem Route.length (h : Route i es t) : es.length ≤ cost := by
  obtain ⟨a,u,d,path,rfl,rfl⟩ := h
  unfold trace cost
  simp only [List.length_append,List.length_singleton,path.entry.event_count,
    path.multiply.event_count,path.tail.event_count]
  rw [Crypto.Kzg.FrMul.ARM64.verified_code.1]
  decide +kernel

theorem Route.public (same : Crypto.Kzg.FrCanonical.ARM64.SamePublic i j) (h : Route i es s) (g : Route j fs t) :
    es = fs := by
  obtain ⟨_,_,_,p,rfl,_⟩ := h
  obtain ⟨_,_,_,q,rfl,_⟩ := g
  exact Crypto.Kzg.FrCanonical.ARM64.public_trace same p q

theorem retained (r : Crypto.Kzg.FrCanonical.ARM64.Result i t) : Kept i.cpu t :=
  ⟨r.running,r.returns,r.abi.stack,
    congrFun r.abi.nonvolatile 1,
    congrFun r.abi.nonvolatile 2,
    congrFun r.abi.nonvolatile 3,
    congrFun r.abi.nonvolatile 5,
    congrFun r.abi.nonvolatile 6,
    congrFun r.abi.nonvolatile 7,
    congrFun r.abi.nonvolatile 4,
    congrFun r.abi.nonvolatile 8,
    congrFun r.abi.nonvolatile 9⟩

theorem encoded (r : Crypto.Kzg.FrCanonical.ARM64.Result i t) :
    toLE 32 (residue (view t) (outputRegion i.cpu).base) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue (view i.cpu) (inputRegion i.cpu).base)) := by
  exact r.bytes

theorem run (i : Crypto.Kzg.FrCanonical.ARM64.Invocation base) : ∃ t es, Serial i es t := by
  have ready := call_ready i
  obtain ⟨v,mem,value,pc,live,ok⟩ := ready.multiply
  have frame := return_frame ready v mem
  obtain ⟨a,u,d,path⟩ := actual_path i ready pc live frame
  have result := serial_result ready v mem value live ok frame
  refine ⟨_,_,⟨a,u,d,path,rfl,rfl⟩,retained result,encoded result,?_⟩
  intro p stack out
  unfold view
  rw [frame.memory,mem,writeLimbs,writeWords_outside _ _ _ _ _ (caller_outside_delta _ i.outputValid p out)]
  exact ready.frame p stack

#print axioms run
#print axioms Route.public
end Session.Canonical

end Crypto.Kzg.G1Lincomb.ARM64
