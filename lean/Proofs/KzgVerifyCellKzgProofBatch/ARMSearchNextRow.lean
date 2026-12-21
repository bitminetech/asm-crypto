import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.ARMRowBindings
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchContinue

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : State}

theorem Continue.bindings {u : State} (h : Continue c l v (stack u) p key s)
    (b : Rows.Bindings l v u s p.keys.size) :
    Rows.Bindings l v u (resumed p.keys key s) (p.push key).keys.size := by
  obtain ⟨_,keep,data,_⟩ := h.effect
  obtain ⟨sp,_,a,_,x,y,_,_,_,_⟩ := keep
  exact ⟨sp.trans b.sp,a.trans b.keys,x.trans b.cells,y.trans b.proofs,data.slots.pointers,data.slots.count⟩

theorem Continue.image (h : Continue c l v k p key s) :
    Installed c (resumed p.keys key s) := by
  obtain ⟨_,path,_,_⟩ := h.paired h
  exact Blocks.keep path h.gate.image

#print axioms Continue.bindings
#print axioms Continue.image
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
