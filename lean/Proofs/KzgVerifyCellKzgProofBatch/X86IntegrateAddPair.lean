import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateAdd

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

attribute [local irreducible] added addEntry total addBase

theorem AddSite.paired (h : AddSite c l v p y es u i j sum coeff s) (g : AddSite c l v p y es w i j sum coeff t)
    (same : stack u = stack w) :
    ∃ log, AddRun c s log ∧ AddRun c t log := by
  obtain ⟨a,b,d,sp,link⟩ := h.visit.fields
  obtain ⟨a',b',d',sp',link'⟩ := g.visit.fields
  rw [← h.machine] at a b d sp link
  rw [← g.machine] at a' b' d' sp' link'
  unfold Sum.sumSlot at d d'
  rw [same] at d sp
  unfold temp at b b'
  rw [same] at b
  have pc := h.child.pc.trans g.child.pc.symm
  have first := a.trans a'.symm
  have second := b.trans b'.symm
  have out := d.trans d'.symm
  have stackEq := sp.trans sp'.symm
  obtain ⟨e,left⟩ := Crypto.Kzg.FrAdd.X86_64.Quotient.native_path h.child
  obtain ⟨r,right⟩ := Crypto.Kzg.FrAdd.X86_64.Quotient.native_path g.child
  have eq : e = r := by
    exact Crypto.Kzg.FrAdd.X86_64.public_trace left right ⟨pc,fun _ => ⟨first,second⟩,out,stackEq⟩ h.child.pc
  subst r
  have len : e.length = addCost := left.event_count
  rw [h.machine,h.authority] at left
  rw [g.machine,g.authority] at right
  refine ⟨e,⟨?_,len⟩,⟨?_,len⟩⟩
  · unfold added; exact left
  · unfold added; exact right

#print axioms AddSite.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
