import Proofs.KzgG1Fft.X86NegRun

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


open Crypto.BlsG1Neg.X86Profiles
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)

namespace Session.Neg
variable {w : Session} {s t : Cpu} {b : Bool} {c : Cursor}
variable {addr : Address} {es fs : Events}
variable {adx : Bool}
variable {i j : Crypto.BlsG1Neg.X86Profiles.Caller adx addr}

variable {a : Family w} {k : Storage w}

def Embed (a : Family w) := ∀ (b : Bool) (i : Crypto.BlsG1Neg.X86Profiles.Caller w.adx w.negAt)
    {es t}, i.authority = w.auth b → Route i es t → a.path b i.cpu es t

theorem Route.preserve (r : Route i es t) (h : w.Ready b i.cpu) (auth : i.authority = w.auth b) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view i.cpu).perm p := by
  obtain ⟨_,_,_,p,rfl,rfl⟩ := r
  apply h.x86
  intro q ro
  exact p.actual.keeps_unwritable q (fun hit => ro (auth ▸ hit.1))

theorem deliver (embed : Embed a) (h : w.Incoming b .neg c s)
    (im : NegImage k.rom w.adx w.negAt (w.auth b) s) (r : Serial (call k h im) es t) :
    Family.Child a b .neg c s es t := by
  obtain ⟨ready,perm⟩ := r.path.preserve h.active.ready rfl
  refine ⟨embed b _ rfl r.path,ready,r.kept,perm,?_,?_⟩
  · intro p hf ho
    apply r.outside p
    · exact mt ((space k h).inside p) hf
    · change ¬(wholePoint (xDestination s)).Contains p
      rw [output h]
      exact ho
  · have z : Crypto.BlsG1Neg.Result (readPoint (view s) (s.regs.get .rdi)) (readPoint (view t) (s.regs.get .rsi)) := r.value
    rw [h.params.1,h.params.2.1] at z
    exact z

theorem service (im : NegLoaded k) (embed : Embed a) (budget : 7 + cost ≤ a.cost) :
    Family.Service a .neg := by
  intro c U h
  have img (b : Bool) := im b (U b) ((h b).active.stable k)
  let x := call k (h false) (img false)
  let y := call k (h true) (img true)
  have same : Crypto.BlsG1Neg.X86Profiles.SamePublic (restrict x) (restrict y) :=
    ⟨(h false).params.1.trans (h true).params.1.symm,
      (h false).params.2.1.trans (h true).params.2.1.symm,
      (h false).stack.trans (h true).stack.symm⟩
  obtain ⟨u,es,p⟩ := run x
  obtain ⟨v,fs,q⟩ := run y
  have eq := Route.public p.path q.path same
  subst fs
  exact Family.pair (U := U) ((Nat.add_le_add_left p.path.length 7).trans budget)
    (deliver (k := k) embed (h false) (img false) p) (deliver (k := k) embed (h true) (img true) q)

#print axioms service
end Session.Neg

end Crypto.Kzg.G1Fft.X86_64
