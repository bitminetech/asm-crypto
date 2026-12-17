import Proofs.KzgG1Lincomb.X86ADXAddEntry
import Proofs.KzgG1Fft.X86ADXAddRun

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


open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.Standard (stages)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add.Standard.X86_64.ADX
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView)

namespace Session.AddADX
variable {w : Session} {s t : Cpu} {b : Bool} {op : Site} {c : Cursor}

variable {a : Family w} {k : Storage w} {es : Events}

def Embed (a : Family w) := ∀ (b : Bool) {s es t}, w.adx = true →
  Crypto.X86_64.Linked.LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.ADX.family (address w)) (w.auth b) s es t → a.path b s es t

def cost := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.cost

theorem kept {base} {i : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Call base} (r : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run i es t) :
    Kept i.cpu t :=
  ⟨r.live,r.pc,r.sp,
    r.saved 0,r.saved 1,r.saved 2,r.saved 4,r.saved 5,r.saved 3⟩

theorem deliver (embed : Embed a) (profile : w.adx = true) (h : w.Incoming b op c s) (g : Addition op)
    (im : Code k.rom (address w) (w.auth b) s) (r : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run (prepareCall k h g im) es t) :
    Family.Child a b op c s es t := by
  have ready : w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
    h.active.ready.x86 r.path.keeps_unwritable
  refine ⟨embed b profile r.path,ready.1,kept r,ready.2,?_,?_⟩
  · intro p hf ho
    have outside : ¬(pointRegion (s.regs.get .rdx)).Contains p := by
      rw [h.params.2.2 g.third]
      have width := h.operands.z.width.trans g.width.1
      unfold pointRegion
      rw [← width]
      exact ho
    have eq := r.frame p (mt ((space k h).inside p) hf) outside
    exact congrArg (fun v : BitVec 8 => (Arm64.Memory.ofFn (fun _ => v)).cells p) eq
  · have z : pointValue (view t) (s.regs.get .rdx) = Crypto.BlsG1Add.reference
        (readPoint (view s) (s.regs.get .rdi)) (readPoint (view s) (s.regs.get .rsi)) := r.value
    rw [h.params.1,h.params.2.1,g.second,h.params.2.2 g.third] at z
    exact g.result z

theorem service (g : Addition op) (profile : w.adx = true) (im : Loaded k) (embed : Embed a)
    (budget : 7 + cost ≤ a.cost) : Family.Service a op := by
  intro c U h
  have img (b : Bool) := im profile b (U b) ((h b).active.stable k) (pc_eq (h b) g)
  let x := prepareCall k (h false) g (img false)
  let y := prepareCall k (h true) g (img true)
  have same : Crypto.BlsG1Add.Standard.X86_64.ADX.SamePublic x.cpu y.cpu :=
    ⟨(h false).site.trans (h true).site.symm,
      (h false).stack.trans (h true).stack.symm,
      (h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,
      ((h false).params.2.2 g.third).trans ((h true).params.2.2 g.third).symm,
      (h false).linkReg.trans (h true).linkReg.symm⟩
  obtain ⟨u,es,p⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run x
  obtain ⟨v,fs,q⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run y
  have eq := p.public q same
  subst fs
  exact Family.pair (U := U) (by rw [p.length];exact budget)
    (deliver (k := k) embed profile (h false) g (img false) p)
    (deliver (k := k) embed profile (h true) g (img true) q)

#print axioms service
end Session.AddADX

end Crypto.Kzg.G1Lincomb.X86_64
