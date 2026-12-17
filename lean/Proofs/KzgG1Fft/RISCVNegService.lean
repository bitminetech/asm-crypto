import Proofs.KzgG1Fft.RISCVNegRun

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


open Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Poly1305.RISCV64 (loaded)

namespace Session.Neg
variable {w : Session} {s t : CPU} {b : Bool} {c : Cursor}
variable {addr : Address} {es fs : Events}
variable {i j : Crypto.BlsG1Neg.RISCV64Actual.Invocation addr}

variable {a : Family w} {k : Storage w}

def Embed (a : Family w) := ∀ (b : Bool) (i : Crypto.BlsG1Neg.RISCV64Actual.Invocation w.negAt)
    {es t}, Route i es t → a.path b i.cpu es t

theorem Route.preserve (r : Route i es t) (h : w.Ready b i.cpu) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view i.cpu).perm p := by
  obtain ⟨_,_,_,p,rfl,rfl⟩ := r
  obtain ⟨g,u⟩ := preservePoly h p.path.setup
  obtain ⟨j,v⟩ := preservePoly g p.path.field
  obtain ⟨l,z⟩ := preservePoly j p.path.finish
  exact ⟨l,fun p => (z p).trans ((v p).trans (u p))⟩

theorem deliver (embed : Embed a) (h : w.Incoming b .neg c s)
    (im : NegImage k.rom w.negAt s) (r : Serial (call k h im) es t) :
    Family.Child a b .neg c s es t := by
  obtain ⟨ready,perm⟩ := r.path.preserve h.active.ready
  refine ⟨embed b _ r.path,ready,r.kept,perm,?_,?_⟩
  · intro p hf ho
    apply r.outside p
    · exact mt ((space k h).inside p) hf
    · change ¬(wholePoint (destination s)).Contains p
      rw [output h]
      exact ho
  · have z : Crypto.BlsG1Neg.Result (readPoint (view s) (s.reg 10#5)) (readPoint (view t) (s.reg 11#5)) := r.value
    rw [h.params.1,h.params.2.1] at z
    exact z

theorem service (im : NegLoaded k) (embed : Embed a) (budget : 7 + cost ≤ a.cost) :
    Family.Service a .neg := by
  intro c U h
  have img (b : Bool) := im b (U b) ((h b).active.stable k)
  let x := call k (h false) (img false)
  let y := call k (h true) (img true)
  have same : Crypto.BlsG1Neg.RISCV64Actual.SamePublic x y :=
    ⟨(h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,
      (h false).stack.trans (h true).stack.symm,
      (h false).linkReg.trans (h true).linkReg.symm⟩
  obtain ⟨u,es,p⟩ := run x
  obtain ⟨v,fs,q⟩ := run y
  have eq := Route.public p.path q.path same
  subst fs
  exact Family.pair (U := U) ((Nat.add_le_add_left p.path.length 7).trans budget)
    (deliver (k := k) embed (h false) (img false) p) (deliver (k := k) embed (h true) (img true) q)

#print axioms service
end Session.Neg

end Crypto.Kzg.G1Fft.RISCV64
