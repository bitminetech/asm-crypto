import Proofs.KzgVerifyCellKzgProofBatch.TableUpdate
import Proofs.KzgVerifyCellKzgProofBatch.ARMRowBindings
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchNextRow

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

theorem Continue.size (h : Continue c l v k p key s) :
    (resumed p.keys key s).readReg64 .x26 = s.readReg64 .x26 := by
  exact h.effect.2.1.2.2.2.2.2.2.2.2.1

theorem Continue.cursor (h : Continue c l v k p key s)
    (n : (s.readReg64 .x26).toNat = v.commitments.size) :
    Rows.Cursor c .commitments (p.push key).size v.commitments.size (resumed p.keys key s) := by
  obtain ⟨pc,keep,data,r⟩ := h.effect
  have bound : (p.push key).size < 2^64 :=
    lt_of_le_of_lt data.stored.valid.count (n ▸ (s.readReg64 .x26).isLt)
  have index : (row (resumed p.keys key s)).toNat = (p.push key).size := by
    rw [r,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  exact ⟨pc,h.image,index,(congrArg BitVec.toNat h.size).trans n,
    keep.2.2.2.2.2.2.2.2.2.trans h.gate.live⟩

#print axioms Continue.size
#print axioms Continue.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
