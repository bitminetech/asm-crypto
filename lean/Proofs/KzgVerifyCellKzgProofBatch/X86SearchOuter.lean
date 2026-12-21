import Proofs.KzgVerifyCellKzgProofBatch.TableCount
import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.X86RowBindings
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchNextRow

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

theorem Continue.size (h : Continue c l v k p key s) :
    Rows.count (resumed p.keys key s) = Rows.count s := by
  obtain ⟨_,keep,mem,_⟩ := h.resume.effect
  simp only [Rows.count,byteView_read64,keep.1,mem,h.stack,h.toPositioned.snapshot.changes_eq]
  exact h.table.total h.lt key _

theorem Continue.cursor (h : Continue c l v k p key s)
    (n : (Rows.count s).toNat = v.commitments.size)
    (target : canonical (c.base + 565#64) = true)
    (rights : Rows.Grants c .commitments .test (resumed p.keys key s)) :
    Rows.Cursor c .commitments (p.push key).size v.commitments.size (resumed p.keys key s) := by
  obtain ⟨pc,keep,data,r⟩ := h.effect
  have bound : (p.push key).size < 2^64 :=
    lt_of_le_of_lt data.stored.valid.count (n ▸ (Rows.count s).isLt)
  have index : (row (resumed p.keys key s)).toNat = (p.push key).size := by
    rw [r,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  refine ⟨pc,h.image,index,(congrArg BitVec.toNat h.size).trans n,
    keep.2.2.2.2.2.2.2.trans h.gate.live,?_,rights⟩
  rw [pc,RowSite.exit]
  exact target

#print axioms Continue.size
#print axioms Continue.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
