import Proofs.KzgFft.ARMReturned
import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands
import Proofs.KzgVerifyCellKzgProofBatch.ARMSumChild

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args located launch result

theorem Site.paired (h : Site c l v p y u i s) (g : Site c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Run c s log ∧ Run c t log := by
  obtain ⟨a,b,d,sp,link⟩ := h.visit.fields
  obtain ⟨a',b',d',sp',link'⟩ := g.visit.fields
  rw [← h.machine] at a b d sp link
  rw [← g.machine] at a' b' d' sp' link'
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
    intro j hit
    change j ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact first
    · exact second
    · exact out
    · exact ret
  subst r
  have len : e.length = cost := left.event_count
  rw [h.machine] at left
  rw [g.machine] at right
  refine ⟨e,⟨?_,len⟩,⟨?_,len⟩⟩
  · unfold result; exact left
  · unfold result; exact right

#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
