import Proofs.KzgG1Lincomb.RISCVAddEntry
import Proofs.KzgG1Fft.RISCVAddRun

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


open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.Standard (stages)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add.Standard.RISCV64
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

namespace Session.Add
variable {w : Session} {s t : CPU} {b : Bool} {op : Site} {c : Cursor}

variable {a : Family w} {k : Storage w} {es : Events}

def Embed (a : Family w) := ∀ (b : Bool) {s : CPU} {es t}, s.pc = address w →
  Crypto.BlsG1Add.Standard.RISCV64.Path s s es t → a.path b s es t

def cost := Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.cost


theorem preserveSegment {bytes base} (h : w.Ready b s)
    (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s es t) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  induction run with
  | nil => exact ⟨h,fun _ => rfl⟩
  | @step s t op events _ g _ ih =>
    obtain ⟨r,perm⟩ := ih (h.extended (op := .core op) g)
    exact ⟨r,fun p => (perm p).trans (op.permissions s p)⟩

theorem preservePath {u : CPU} (h : w.Ready b s)
    (run : Crypto.BlsG1Add.Standard.RISCV64.Path u s es t) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  induction run with
  | nil => exact ⟨h,fun _ => rfl⟩
  | segment _ seg _ ih =>
    obtain ⟨r,v⟩ := preserveSegment h seg
    obtain ⟨ready,p⟩ := ih r
    exact ⟨ready,fun q => (p q).trans (v q)⟩

theorem kept {base} {i : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Call base} (r : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.Run i es t) :
    Kept i.cpu t :=
  ⟨True.intro,r.caller.pc,r.caller.sp,
    r.caller.saved 2,r.caller.saved 3,r.caller.saved 4,r.caller.saved 5,r.caller.saved 6,r.caller.saved 7,r.caller.saved 8,r.caller.saved 9,r.caller.saved 10⟩

theorem deliver (embed : Embed a) (h : w.Incoming b op c s) (g : Addition op)
    (im : Code k.rom (address w) s) (r : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.Run (prepareCall k h g im) es t) :
    Family.Child a b op c s es t := by
  have ready : w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
    preservePath h.active.ready r.path
  refine ⟨embed b (pc_eq h g) r.path,ready.1,kept r,ready.2,?_,?_⟩
  · intro p hf ho
    have outside : ¬(pointRegion (s.reg 12#5)).Contains p := by
      rw [h.params.2.2 g.third]
      have width := h.operands.z.width.trans g.width.1
      unfold pointRegion
      rw [← width]
      exact ho
    have eq := r.frame p (mt ((space k h).inside p) hf) outside
    exact eq
  · have z : pointValue (view t) (s.reg 12#5) = Crypto.BlsG1Add.reference
        (readPoint (view s) (s.reg 10#5)) (readPoint (view s) (s.reg 11#5)) := r.value
    rw [h.params.1,h.params.2.1,g.second,h.params.2.2 g.third] at z
    exact g.result z

theorem service (g : Addition op) (im : Loaded k) (embed : Embed a)
    (budget : 7 + cost ≤ a.cost) : Family.Service a op := by
  intro c U h
  have img (b : Bool) := im b (U b) ((h b).active.stable k) (pc_eq (h b) g)
  let x := prepareCall k (h false) g (img false)
  let y := prepareCall k (h true) g (img true)
  have same : Crypto.BlsG1Add.Standard.RISCV64.SamePublic x.cpu y.cpu :=
    ⟨(h false).site.trans (h true).site.symm,
      (h false).stack.trans (h true).stack.symm,
      (h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,
      ((h false).params.2.2 g.third).trans ((h true).params.2.2 g.third).symm,
      (h false).linkReg.trans (h true).linkReg.symm⟩
  obtain ⟨u,es,p⟩ := Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.run x
  obtain ⟨v,fs,q⟩ := Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.run y
  have eq := p.public q same
  subst fs
  exact Family.pair (U := U) (by rw [p.length];exact budget)
    (deliver (k := k) embed (h false) g (img false) p)
    (deliver (k := k) embed (h true) g (img true) q)

#print axioms service
end Session.Add

end Crypto.Kzg.G1Lincomb.RISCV64
