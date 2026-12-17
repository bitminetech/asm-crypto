import Proofs.KzgG1Lincomb.X86Service
import Proofs.KzgG1Lincomb.X86ScalarRun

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


variable {a : Family w} {k : Storage w}

def Embed (a : Family w) := ∀ (b : Bool) (i : Crypto.Kzg.FrCanonical.X86_64.Invocation w.canonicalAt)
    {es t}, i.authority = w.auth b → Route i es t → a.path b i.cpu es t

theorem Route.preserve (r : Route i es t) (h : w.Ready b i.cpu) (auth : i.authority = w.auth b) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view i.cpu).perm p := by
  obtain ⟨_,_,_,p,rfl,rfl⟩ := r
  apply h.x86
  intro q ro
  exact p.linked.keeps_unwritable q (fun hit => ro (auth ▸ hit.1))

theorem deliver (embed : Embed a) (h : w.Incoming b .canonical c s)
    (im : CanonicalImage k.rom w.canonicalAt (w.auth b) s)
    (r : Serial (call k h im) es t) :
    Family.Child a b .canonical c s es t := by
  obtain ⟨ready,perm⟩ := r.path.preserve h.active.ready rfl
  refine ⟨embed b _ rfl r.path,ready,r.kept,perm,?_,?_⟩
  · intro p hf ho
    apply r.outside p
    · exact mt ((owned_space k h).inside p) hf
    · change ¬(outputRegion s).Contains p
      rw [target h]
      exact ho
  · have z : toLE 32 (residue (view t) (outputRegion s).base) =
        Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue (view s) (inputRegion s).base)) := r.bytes
    rw [source h,target h] at z
    exact z

theorem service (im : CanonicalLoaded k) (embed : Embed a) (budget : 7 + cost ≤ a.cost) :
    Family.Service a .canonical := by
  intro c U h
  have img (b : Bool) := im b (U b) ((h b).active.stable k)
  let x := call k (h false) (img false)
  let y := call k (h true) (img true)
  have same : Crypto.Kzg.FrCanonical.X86_64.SamePublic x y :=
    ⟨(h false).stack.trans (h true).stack.symm,(h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,(h false).linkReg.trans (h true).linkReg.symm⟩
  obtain ⟨u,es,p⟩ := run x
  obtain ⟨v,fs,q⟩ := run y
  have eq := Route.public same p.path q.path
  subst fs
  exact Family.pair (U := U) ((Nat.add_le_add_left p.path.length 7).trans budget)
    (deliver (k := k) embed (h false) (img false) p) (deliver (k := k) embed (h true) (img true) q)

#print axioms service
end Session.Canonical

end Crypto.Kzg.G1Lincomb.X86_64
