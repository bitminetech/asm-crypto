import Proofs.KzgG1Lincomb.RISCVCanonical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.Kzg.FrCanonical.RISCV64
open Crypto.Kzg.BatchInverse (Scratch residue write_of_perm exec_of_perm)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.RISCV64 (BorrowAgreement)

namespace Session.Canonical
variable {base : Address} {s t : CPU} {es fs : Events}
variable {i j : Crypto.Kzg.FrCanonical.RISCV64.Invocation base} {w : Session} {b : Bool} {c : Cursor}

def cost := Crypto.Kzg.FrCanonical.RISCV64.stepBound

def trace (i : Crypto.Kzg.FrCanonical.RISCV64.Invocation base) (a u d : Events) := a ++ u ++ d

def Route (i : Crypto.Kzg.FrCanonical.RISCV64.Invocation base) (es : Events) (t : CPU) :=
  ∃ a u d, Crypto.Kzg.FrCanonical.RISCV64.Path i a u d ∧ es = trace i a u d ∧ t = Crypto.Kzg.FrCanonical.RISCV64.finished i.cpu

structure Serial (i : Crypto.Kzg.FrCanonical.RISCV64.Invocation base) (es : Events) (t : CPU) : Prop where
  path : Route i es t
  kept : Kept i.cpu t
  bytes : toLE 32 (residue (view t) (outputRegion i.cpu).base) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue (view i.cpu) (inputRegion i.cpu).base))
  outside : ∀ p, ¬(stackRegion i.cpu).Contains p → ¬(outputRegion i.cpu).Contains p →
    (view t).cells p = (view i.cpu).cells p

theorem Route.length (h : Route i es t) : es.length ≤ cost := by
  obtain ⟨a,u,d,path,rfl,rfl⟩ := h
  unfold trace cost
  simp only [List.length_append,path.wrapper.event_count,path.inner.event_count,
    path.tail.event_count,Crypto.Kzg.FrCanonical.RISCV64.stepBound,Nat.le_refl]

theorem Route.public (same : Crypto.Kzg.FrCanonical.RISCV64.SamePublic i j) (h : Route i es s) (g : Route j fs t) :
    es = fs := by
  obtain ⟨_,_,_,p,rfl,_⟩ := h
  obtain ⟨_,_,_,q,rfl,_⟩ := g
  exact Crypto.Kzg.FrCanonical.RISCV64.same_trace same p q

theorem retained (r : Crypto.Kzg.FrCanonical.RISCV64.Result i t) : Kept i.cpu t :=
  ⟨True.intro,r.pc,r.sp,
    r.calleeSaved 2,
    r.calleeSaved 3,
    r.calleeSaved 4,
    r.calleeSaved 5,
    r.calleeSaved 6,
    r.calleeSaved 7,
    r.calleeSaved 8,
    r.calleeSaved 9,
    r.calleeSaved 10⟩

theorem encoded (r : Crypto.Kzg.FrCanonical.RISCV64.Result i t) :
    toLE 32 (residue (view t) (outputRegion i.cpu).base) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue (view i.cpu) (inputRegion i.cpu).base)) := by
  exact r.bytes

theorem run (i : Crypto.Kzg.FrCanonical.RISCV64.Invocation base) : ∃ t es, Serial i es t := by
  obtain ⟨v,ret⟩ := i.native_mul
  obtain ⟨a,u,d,path⟩ := native_path i v ret
  have result := result_of_schedule i path ret (BorrowAgreement.refl _ _)
  exact ⟨_,_,⟨a,u,d,path,rfl,rfl⟩,retained result,encoded result,fun p hs ho => outside_writes i ret p ho hs⟩

#print axioms run
#print axioms Route.public
end Session.Canonical

end Crypto.Kzg.G1Lincomb.RISCV64
