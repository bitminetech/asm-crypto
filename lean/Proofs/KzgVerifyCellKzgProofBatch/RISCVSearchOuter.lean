import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowBindings
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchNextRow

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

open Table (Room Stored Prefix cell source update)
open Block (destination)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {p : Prefix} {key : KZGCommitment}
  {c : Context} {s t : CPU}

theorem Continue.size (h : Continue c l v k p key s) :
    (resumed p.keys key s).reg 24 = s.reg 24 := by
  exact h.effect.2.1.2.2.2.2.2.2.2.2

theorem Continue.cursor (h : Continue c l v k p key s)
    (n : (s.reg 24).toNat = v.commitments.size) :
    Rows.Cursor c .commitments (p.push key).size v.commitments.size (resumed p.keys key s) := by
  obtain ⟨pc,keep,data,r⟩ := h.effect
  have bound : (p.push key).size < 2^64 :=
    lt_of_le_of_lt data.stored.valid.count (n ▸ (s.reg 24).isLt)
  have index : (row (resumed p.keys key s)).toNat = (p.push key).size := by
    rw [r,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  exact ⟨pc,h.image,index,(congrArg BitVec.toNat h.size).trans n,⟨rfl,trivial⟩⟩

#print axioms Continue.size
#print axioms Continue.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
