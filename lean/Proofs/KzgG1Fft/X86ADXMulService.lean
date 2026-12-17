import Proofs.KzgG1Fft.X86ADXMulEntry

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


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.X86_64.ADX
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned stackAndLink entryLink ScalarPublic ScalarResult)

namespace Session.MultiplyADX
variable {w : Session} {s t : Cpu} {b : Bool} {c : Cursor}

variable {a : Family w} {k : Storage w} {es : Events}
def cost := Crypto.BlsG1Mul.Standard.X86_64.ADX.traceBound

def Embed (a : Family w) := ∀ (b : Bool) {s es t}, w.adx = true →
  Crypto.X86_64.Linked.LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (address w)) (w.auth b) s es t → a.path b s es t

theorem kept (r : Crypto.BlsG1Mul.Standard.X86_64.Returned s t t) : Kept s t :=
  ⟨r.live,r.pc,r.stack,
    r.saved 0,r.saved 1,r.saved 2,r.saved 4,r.saved 5,r.saved 3⟩


theorem scalar_value (s : Cpu) : (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .rsi)).value =
    residue (view s) (s.regs.get .rsi) := by
  simp only [Crypto.P256.ModMul.X86_64.readLimbs,Crypto.X86_64.byteView_read64,view,
    residue,Crypto.P256.ModAdd.ARM64.readLimbs]
  <;> rfl

theorem deliver (k : Storage w) (embed : Embed a) (profile : w.adx = true) (h : w.Incoming b .mul c s)
    (path : Crypto.X86_64.Linked.LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (address w)) (w.auth b) s es t) (r : Crypto.BlsG1Mul.Standard.X86_64.Returned s t t)
    (frame : ∀ p, ¬(callerOwned s).Contains p → ¬(pointOutput s).Contains p →
      (view t).cells p = (view s).cells p)
    (z : pointValue (view t) (s.regs.get .rdx) = coordinates (Crypto.BlsG1Mul.reference
      (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .rsi)).value (decode (readPoint (view s) (s.regs.get .rdi))))) :
    Family.Child a b .mul c s es t := by
  have ready : w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
    h.active.ready.x86 path.keeps_unwritable
  refine ⟨embed b profile path,ready.1,kept r,ready.2,?_,?_⟩
  · intro p hf ho
    apply frame p (mt ((space k h).inside p) hf)
    rw [output h]
    exact ho
  · rw [scalar_value,h.params.1,h.params.2.1,h.params.2.2 (.inl rfl)] at z
    exact z

theorem service (profile : w.adx = true) (im : Loaded k) (embed : Embed a)
    (budget : 7 + cost ≤ a.cost) : Family.Service a .mul := by
  intro c U h
  unfold cost at budget
  have img (b : Bool) := im profile b (U b) ((h b).active.stable k) (h b).site
  let x := resources k (h false) (img false)
  let y := resources k (h true) (img true)
  have same : ScalarPublic (U false) (U true) :=
    ⟨(h false).stack.trans (h true).stack.symm,
      (h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,
      ((h false).params.2.2 (.inl rfl)).trans ((h true).params.2.2 (.inl rfl)).symm,
      (h false).linkReg.trans (h true).linkReg.symm⟩
  obtain ⟨u,v,es,p,q,ru,rv,len⟩ := Crypto.BlsG1Mul.Standard.X86_64.ADX.scalar_serial_pair (U false) (U true)
    x.serial y.serial same (Crypto.BlsG1Mul.Standard.X86_64.ADX.nativeInput (U false)) (Crypto.BlsG1Mul.Standard.X86_64.ADX.nativeInput (U true))
    (Crypto.BlsG1Mul.Standard.X86_64.ADX.caller_input x) (Crypto.BlsG1Mul.Standard.X86_64.ADX.caller_input y)
  exact Family.pair (U := U) ((Nat.le_of_eq (congrArg (7 + ·) len)).trans budget)
    (deliver k embed profile (h false)
      (Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
        (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset x.authority
          (Crypto.BlsG1Mul.Standard.X86_64.ADX.scopeAt (address w) x.cpu) (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt (address w))) p)
      ru.returned ru.frame ru.value)
    (deliver k embed profile (h true)
      (Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
        (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset y.authority
          (Crypto.BlsG1Mul.Standard.X86_64.ADX.scopeAt (address w) y.cpu) (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt (address w))) q)
      rv.returned rv.frame rv.value)

#print axioms service
end Session.MultiplyADX

end Crypto.Kzg.G1Fft.X86_64
