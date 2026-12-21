import Proofs.KzgVerifyCellKzgProofBatch.SearchRecord
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchReset

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open SearchSlots (Encoded Separate)

structure Contents (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) : Prop where
  current : Encoded (s.sp) s.mem (second s) key
  outside : ∀ i ≤ keys.size, Separate (s.sp) (entry s i)
  keysAt : ∀ (i : Nat) (lt : i < keys.size),
    Encoded (s.sp) s.mem (pointer s i) keys[i]

variable {c : Context} {s : State} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Contents.advance (data : Contents keys key s) (miss : Miss c keys key j s) :
    Contents keys key (advanced s) := by
  obtain ⟨_,keep,m,q,_⟩ := miss.effect
  constructor
  · rw [keep.1,m,q]
    exact data.current.step _
  · intro i le
    rw [keep.1,(miss.addresses i).1]
    exact data.outside i le
  · intro i lt
    rw [keep.1,m,miss.pointer_eq i (data.outside i lt.le)]
    exact (data.keysAt i lt).step _

theorem Misses.contents (h : Misses c keys key s j) (data : Contents keys key s) :
    Contents keys key (seek s j) := by
  induction j with
  | zero => exact data
  | succ i ih =>
    exact (ih (fun k lt => h k (by omega))).advance (h i (by omega))

#print axioms Contents.advance
#print axioms Misses.contents
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
