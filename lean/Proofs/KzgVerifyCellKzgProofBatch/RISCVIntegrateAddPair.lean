import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateAdd

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.AES128CTR.RISCV64 (observations observations_length)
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
  have ret := link.trans link'.symm
  have left := Sum.path h.child
  have right := Sum.path g.child
  have eq := Crypto.Kzg.FrAdd.RISCV64.public_trace (s := h.child.cpu) (t := g.child.cpu)
    ⟨pc,first,second,out,ret,stackEq⟩
  rw [← eq] at right
  rw [h.machine] at left
  rw [h.machine,g.machine] at right
  refine ⟨observations Crypto.Kzg.FrAdd.RISCV64.code (addEntry c s),⟨?_,observations_length _ _⟩,⟨?_,observations_length _ _⟩⟩
  · unfold added; exact left
  · unfold added; exact right

#print axioms AddSite.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
