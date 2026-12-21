import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.X86RowBindings
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchContinue

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.X86_64 (byteView_read64 byteView_write64)
open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : Cpu}

theorem Continue.bindings {u : Cpu} (h : Continue c l v (stack u) p key s)
    (b : Rows.Bindings l v u s p.keys.size) :
    Rows.Bindings l v u (resumed p.keys key s) (p.push key).keys.size := by
  obtain ⟨_,keep,data,_⟩ := h.effect
  obtain ⟨sp,_,a,_,x,y,_,_⟩ := keep
  exact ⟨sp.trans b.sp,a.trans b.keys,x.trans b.cells,y.trans b.proofs,data.slots.pointers,data.slots.count⟩

theorem Continue.image (h : Continue c l v k p key s) :
    Installed c (resumed p.keys key s) := by
  obtain ⟨_,path,_,_⟩ := h.paired h
  exact path.keeps_code c.text h.gate.image

#print axioms Continue.bindings
#print axioms Continue.image
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
