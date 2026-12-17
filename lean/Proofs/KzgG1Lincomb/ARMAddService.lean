import Proofs.KzgG1Lincomb.ARMAddEntry
import Proofs.KzgG1Fft.ARMAddRun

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


open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.Standard (stages)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add.Standard.ARM64
open Crypto.BlsG1Add.ARM64 (layout)

namespace Session.Add
variable {w : Session} {s t : State} {b : Bool} {op : Site} {c : Cursor}

variable {a : Family w} {k : Storage w} {es : Events}

def Embed (a : Family w) := ∀ (b : Bool) {s es t},
  FamilyPath (address w) s es t → a.path b s es t

def cost := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.cost

theorem kept {base} {i : Crypto.BlsG1Add.Standard.ARM64.Ambient.Call base} (r : Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.Run i es t) :
    Kept i.cpu t :=
  ⟨r.caller.live,r.caller.returns,r.caller.stack,
    r.caller.saved 2,r.caller.saved 3,r.caller.saved 4,r.caller.saved 6,r.caller.saved 7,r.caller.saved 8,r.caller.saved 5,r.caller.saved 9,r.caller.saved 10⟩

theorem deliver (embed : Embed a) (h : w.Incoming b op c s) (g : Addition op)
    (im : Code k.rom (address w) s) (r : Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.Run (prepareCall k h g im) es t) :
    Family.Child a b op c s es t := by
  have ready : w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
    h.active.ready.arm r.path
  refine ⟨embed b r.path,ready.1,kept r,ready.2,?_,?_⟩
  · intro p hf ho
    have outside : ¬(pointRegion (s.readReg64 .x2)).Contains p := by
      rw [h.params.2.2 g.third]
      have width := h.operands.z.width.trans g.width.1
      unfold pointRegion
      rw [← width]
      exact ho
    have eq := r.frame p (mt ((space k h).inside p) hf) outside
    exact eq
  · have z : pointValue (view t) (s.readReg64 .x2) = Crypto.BlsG1Add.reference
        (readPoint (view s) (s.readReg64 .x0)) (readPoint (view s) (s.readReg64 .x1)) := r.value
    rw [h.params.1,h.params.2.1,g.second,h.params.2.2 g.third] at z
    exact g.result z

theorem service (g : Addition op) (im : Loaded k) (embed : Embed a)
    (budget : 7 + cost ≤ a.cost) : Family.Service a op := by
  intro c U h
  have img (b : Bool) := im b (U b) ((h b).active.stable k) (pc_eq (h b) g)
  let x := prepareCall k (h false) g (img false)
  let y := prepareCall k (h true) g (img true)
  have same : Crypto.BlsG1Add.Standard.ARM64.SamePublic x.cpu y.cpu :=
    ⟨(h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,
      ((h false).params.2.2 g.third).trans ((h true).params.2.2 g.third).symm,
      (h false).stack.trans (h true).stack.symm,
      (h false).linkReg.trans (h true).linkReg.symm⟩
  obtain ⟨u,es,p⟩ := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.run x
  obtain ⟨v,fs,q⟩ := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.run y
  have eq := p.public q same
  subst fs
  exact Family.pair (U := U) (by rw [p.length];exact budget)
    (deliver (k := k) embed (h false) g (img false) p)
    (deliver (k := k) embed (h true) g (img true) q)

#print axioms service
end Session.Add

end Crypto.Kzg.G1Lincomb.ARM64
