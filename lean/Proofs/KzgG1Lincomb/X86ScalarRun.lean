import Proofs.KzgG1Lincomb.X86Canonical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.Kzg.FrCanonical.X86_64
open Crypto.Kzg.BatchInverse (Scratch residue write_of_perm exec_of_perm)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (byteView)

namespace Session.Canonical
variable {base : Address} {s t : Cpu} {es fs : Events}
variable {i j : Crypto.Kzg.FrCanonical.X86_64.Invocation base} {w : Session} {b : Bool} {c : Cursor}

def cost := Crypto.Kzg.FrCanonical.X86_64.stepBound

def trace (i : Crypto.Kzg.FrCanonical.X86_64.Invocation base) (a u d : Events) := a ++ [callEvent i.cpu] ++ u ++ d

def Route (i : Crypto.Kzg.FrCanonical.X86_64.Invocation base) (es : Events) (t : Cpu) :=
  ∃ a u d, Crypto.Kzg.FrCanonical.X86_64.Path i a u d ∧ es = trace i a u d ∧ t = Crypto.Kzg.FrCanonical.X86_64.finished i.cpu

structure Serial (i : Crypto.Kzg.FrCanonical.X86_64.Invocation base) (es : Events) (t : Cpu) : Prop where
  path : Route i es t
  kept : Kept i.cpu t
  bytes : toLE 32 (residue (view t) (outputRegion i.cpu).base) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue (view i.cpu) (inputRegion i.cpu).base))
  outside : ∀ p, ¬(ownedStack i.cpu).Contains p → ¬(outputRegion i.cpu).Contains p →
    (view t).cells p = (view i.cpu).cells p

theorem Route.length (h : Route i es t) : es.length ≤ cost := by
  obtain ⟨a,u,d,path,rfl,rfl⟩ := h
  unfold trace cost
  simp only [List.length_append,List.length_singleton,path.wrapper.event_count,path.inner.event_count,
    path.tail.event_count,Crypto.Kzg.FrCanonical.X86_64.stepBound,Nat.le_refl]

theorem Route.public (same : Crypto.Kzg.FrCanonical.X86_64.SamePublic i j) (h : Route i es s) (g : Route j fs t) :
    es = fs := by
  obtain ⟨_,_,_,p,rfl,_⟩ := h
  obtain ⟨_,_,_,q,rfl,_⟩ := g
  exact Crypto.Kzg.FrCanonical.X86_64.public_trace same p q

theorem retained (r : Crypto.Kzg.FrCanonical.X86_64.Result i t) : Kept i.cpu t :=
  ⟨r.live,r.pc,r.stack,
    r.saved 0,
    r.saved 1,
    r.saved 2,
    r.saved 4,
    r.saved 5,
    r.saved 3⟩

theorem encoded (r : Crypto.Kzg.FrCanonical.X86_64.Result i t) :
    toLE 32 (residue (view t) (outputRegion i.cpu).base) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue (view i.cpu) (inputRegion i.cpu).base)) := by
  exact r.bytes

theorem run (i : Crypto.Kzg.FrCanonical.X86_64.Invocation base) : ∃ t es, Serial i es t := by
  obtain ⟨a,u,d,path⟩ := native_path i
  have same : KeepsBorrowed (scope base i.cpu) (finished i.cpu).mem.read (finished i.cpu).mem.read := fun _ _ => rfl
  have result := transport i same path.linked.keeps_platform
  have fixed : ({(finished i.cpu) with mem := (finished i.cpu).mem} : Cpu) = finished i.cpu := by
    cases finished i.cpu; rfl
  rw [fixed] at result
  refine ⟨_,_,⟨a,u,d,path,rfl,rfl⟩,retained result,encoded result,?_⟩
  intro p stack out
  have h := path.linked.keeps_unwritable p (fun hit => hit.2.elim stack out)
  simp only [view,byteView,Arm64.Memory.ofFn,h]

#print axioms run
#print axioms Route.public
end Session.Canonical

end Crypto.Kzg.G1Lincomb.X86_64
