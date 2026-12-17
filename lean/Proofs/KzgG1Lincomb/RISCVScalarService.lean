import Proofs.KzgG1Lincomb.RISCVService
import Proofs.KzgG1Lincomb.RISCVScalarRun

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


variable {a : Family w} {k : Storage w}

def Embed (a : Family w) := ∀ (b : Bool) (i : Crypto.Kzg.FrCanonical.RISCV64.Invocation w.canonicalAt)
    {es t}, Route i es t → a.path b i.cpu es t

theorem Route.preserve (r : Route i es t) (h : w.Ready b i.cpu) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view i.cpu).perm p := by
  obtain ⟨_,_,_,p,rfl,rfl⟩ := r
  obtain ⟨g,u⟩ := preservePoly h p.wrapper
  obtain ⟨j,v⟩ := preservePoly g p.inner
  obtain ⟨l,z⟩ := preservePoly j p.tail
  exact ⟨l,fun p => (z p).trans ((v p).trans (u p))⟩

theorem deliver (embed : Embed a) (h : w.Incoming b .canonical c s)
    (im : CanonicalImage k.rom w.canonicalAt s)
    (r : Serial (call k h im) es t) :
    Family.Child a b .canonical c s es t := by
  obtain ⟨ready,perm⟩ := r.path.preserve h.active.ready
  refine ⟨embed b _ r.path,ready,r.kept,perm,?_,?_⟩
  · intro p hf ho
    apply r.outside p
    · exact mt ((stack_space k h).inside p) hf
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
  have same : Crypto.Kzg.FrCanonical.RISCV64.SamePublic x y :=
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

end Crypto.Kzg.G1Lincomb.RISCV64
