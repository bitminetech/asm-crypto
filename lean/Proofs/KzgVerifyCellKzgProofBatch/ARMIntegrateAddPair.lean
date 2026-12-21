import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateAdd

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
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
  have pc := h.child.pc.trans g.child.pc.symm
  have first := a.trans a'.symm
  have second := b.trans b'.symm
  have out := d.trans d'.symm
  have stackEq := sp.trans sp'.symm
  have ret := link.trans link'.symm
  obtain ⟨e,left⟩ := Crypto.Kzg.FrAdd.ARM64.Quotient.native_path h.child
  obtain ⟨r,right⟩ := Crypto.Kzg.FrAdd.ARM64.Quotient.native_path g.child
  have eq : e = r := by
    apply Crypto.Kzg.FrAdd.ARM64.public_trace left right
    refine ⟨pc,stackEq,?_⟩
    intro r₀ hit
    change r₀ ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact first
    · exact second
    · exact out
    · exact ret
  subst r
  have len : e.length = addCost := left.event_count
  rw [h.machine] at left
  rw [g.machine] at right
  refine ⟨e,⟨?_,len⟩,⟨?_,len⟩⟩
  · unfold added; exact left
  · unfold added; exact right

#print axioms AddSite.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
