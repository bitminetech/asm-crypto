import Proofs.KzgG1Fft.RISCVMulEntry

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsFp12Conjugate (slice_inside)

namespace Session.Multiply
variable {w : Session} {s t : CPU} {b : Bool} {c : Cursor}

variable {a : Family w} {k : Storage w} {es : Events}
def cost := Crypto.BlsG1Mul.Standard.RISCV64.traceCount

theorem preserve {u : CPU} (h : w.Ready b s)
    (run : Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt u) s es t) : w.Ready b t := by
  induction run with
  | nil => exact h
  | @step s t r op events _ g _ ih => exact ih (h.extended (op := op) g)

def Embed (a : Family w) := ∀ (b : Bool) {s : CPU} {es t}, s.pc = address w →
  Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s es t → a.path b s es t

theorem kept (r : Crypto.BlsG1Double.RISCV64.ReturnFacts s t) : Kept s t :=
  ⟨True.intro,r.pc,r.sp,
    r.saved 2,r.saved 3,r.saved 4,r.saved 6,r.saved 7,r.saved 8,r.saved 9,r.saved 10⟩

theorem deliver (k : Storage w) (embed : Embed a) (h : w.Incoming b .mul c s)
    (path : Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s es t) (r : Crypto.BlsG1Double.RISCV64.ReturnFacts s t)
    (frame : ∀ p, ¬(entryStack s).Contains p → ¬(pointRegion (s.reg 12#5)).Contains p →
      (view t).cells p = (view s).cells p)
    (z : pointValue (view t) (s.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference
      (residue (view s) (s.reg 11#5)) (decode (readPoint (view s) (s.reg 10#5))))) :
    Family.Child a b .mul c s es t := by
  have ready : w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
    ⟨preserve h.active.ready path,path.keeps_permissions⟩
  refine ⟨embed b h.site path,ready.1,kept r,ready.2,?_,?_⟩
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
  have pcEq := (h false).site.trans (h true).site.symm
  obtain ⟨u,v,es,p,q,_,_,ru,rv,_,_,vu,vv,_,_,fu,fv,len⟩ :=
    Crypto.BlsG1Mul.Standard.RISCV64.ambient_entry_return_pair (U false) (U true) x y
      (represented (h false)) (represented (h true)) (point (h false)).2 (point (h true)).2
      pcEq ((h false).stack.trans (h true).stack.symm) (((h false).params.2.2 (.inl rfl)).trans ((h true).params.2.2 (.inl rfl)).symm) ((h false).params.2.1.trans (h true).params.2.1.symm) ((h false).params.1.trans (h true).params.1.symm)
  rw [Crypto.BlsG1Mul.Standard.RISCV64.images_public _ _ pcEq] at q
  exact Family.pair (U := U) ((Nat.le_of_eq (congrArg (7 + ·) len)).trans budget)
    (deliver k embed (h false) p ru fu vu)
    (deliver k embed (h true) q rv fv vv)

#print axioms service
end Session.Multiply

end Crypto.Kzg.G1Fft.RISCV64
