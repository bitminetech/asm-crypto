import Proofs.KzgVerifyCellKzgProofBatch.SearchRecord
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchReset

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

open SearchSlots (Encoded Separate)

structure Contents (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) : Prop where
  current : Encoded (s.regs.get .rsp) (byteView s.mem) (second s) key
  outside : ∀ i ≤ keys.size, Separate (s.regs.get .rsp) (entry s i)
  keysAt : ∀ (i : Nat) (lt : i < keys.size),
    Encoded (s.regs.get .rsp) (byteView s.mem) (pointer s i) keys[i]

variable {c : Context} {s : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
