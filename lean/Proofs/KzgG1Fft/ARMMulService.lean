import Proofs.KzgG1Fft.ARMMulEntry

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


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.ARM64.Standard

namespace Session.Multiply
variable {w : Session} {s t : State} {b : Bool} {c : Cursor}

variable {a : Family w} {k : Storage w} {es : Events}
def cost := Crypto.BlsG1Mul.ARM64.Standard.stepsBound

def programs (addr : Address) (r : Crypto.BlsG1Mul.ARM64.Standard.Image) := r.program addr

theorem arm_path {addr : Address} (p : Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution addr s es t) :
    Crypto.ARM64.Linked.LinkedExecution (programs addr) s es t := by
  induction p with
  | nil s h => exact .nil s h
  | @step s out op r events allowed running site fetched rest ih =>
    refine .step (routine := r) ?_ running site fetched ih
    cases allowed with
    | pure h => exact .pure h
    | common h =>
      cases h with
      | localStep g => exact .localStep g
      | call g => exact .call g

def Embed (a : Family w) := ∀ (b : Bool) {s es t},
  Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution (address w) s es t → a.path b s es t

theorem kept (r : Crypto.BlsG1Double.ARM64.ReturnFacts s t) : Kept s t :=
  ⟨r.live,r.returns,r.stack,
    r.saved 2,r.saved 3,r.saved 4,r.saved 6,r.saved 7,r.saved 8,r.saved 5,r.saved 9,r.saved 10⟩

theorem deliver (k : Storage w) (embed : Embed a) (h : w.Incoming b .mul c s)
    (path : Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution (address w) s es t) (r : Crypto.BlsG1Double.ARM64.ReturnFacts s t)
    (frame : ∀ p, ¬(outerStack s).Contains p → ¬(entryOutput s).Contains p →
      (view t).cells p = (view s).cells p)
    (z : pointValue (view t) (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference
      (residue (view s) (s.readReg64 .x1)) (decode (readPoint (view s) (s.readReg64 .x0))))) :
    Family.Child a b .mul c s es t := by
  have ready : w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
    h.active.ready.arm (arm_path path)
  refine ⟨embed b path,ready.1,kept r,ready.2,?_,?_⟩
  · intro p hf ho
    apply frame p (mt ((space k h).inside p) hf)
    rw [output h]
    exact ho
  · rw [h.params.1,h.params.2.1,h.params.2.2 (.inl rfl)] at z
    exact z

theorem service (im : Loaded k) (embed : Embed a)
    (budget : 7 + cost ≤ a.cost) : Family.Service a .mul := by
  intro c U h
  unfold cost at budget
  have img (b : Bool) := im b (U b) ((h b).active.stable k) (h b).site
  let x := resources k (h false) (img false)
  let y := resources k (h true) (img true)
  have same : Crypto.BlsG1Mul.ARM64.Standard.SamePublic (U false) (U true) :=
    ⟨(h false).stack.trans (h true).stack.symm,
      ((h false).params.2.2 (.inl rfl)).trans ((h true).params.2.2 (.inl rfl)).symm,
      (h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,
      (h false).linkReg.trans (h true).linkReg.symm⟩
  obtain ⟨u,v,es,p,q,len,vu,vv,ru,rv,_,_,fu,fv⟩ := Crypto.BlsG1Mul.ARM64.Standard.functional_trace same
    x.pc y.pc x.loaded y.loaded x.live y.live x.aligned y.aligned x.memory y.memory x.code y.code
    x.canonical y.canonical
  exact Family.pair (U := U) ((Nat.le_of_eq (congrArg (7 + ·) len)).trans budget)
    (deliver k embed (h false) p ru fu vu)
    (deliver k embed (h true) q rv fv vv)

#print axioms service
end Session.Multiply

end Crypto.Kzg.G1Fft.ARM64
