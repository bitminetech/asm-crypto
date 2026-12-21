import Proofs.KzgVerifyCellKzgProofBatch.X86RowCounter
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchAccepted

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

open Crypto.X86_64 (byteView_read64)

variable {c : Context} {s : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {n : Nat}

theorem Misses.row_eq (h : Misses c keys key s n) : row (seek s n) = row s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := h n (Nat.lt_succ_self n)
    exact a.effect.2.2.2.2.trans (ih (fun i lt => h i (by omega)))

theorem Select.row_eq (h : Select c keys key s) : row (selected keys key s) = row s := by
  dsimp only [Select,selected] at *
  split
  · rename_i eq
    rw [if_pos eq] at h
    obtain ⟨_,k,m,_⟩ := h.1.effect
    rw [row,row,k.1,byteView_read64,byteView_read64,m,insertion]
    exact h.2.afterInsert _ _ _ 104#64 (by decide)
  · rename_i ne
    rw [if_neg ne] at h
    exact h.effect.2.2.2.2

theorem Resolve.row_eq (h : Resolve c keys key s)
    (sep : SearchSlots.Separate (s.regs.get .rsp) (Block.destination s)) :
    row (resolved keys key s) = row s := by
  obtain ⟨_,k,m,_⟩ := h.effect
  obtain ⟨_,keep,mem,_,_,d⟩ := h.pick.effect
  have next : row (resolved keys key s) = row (selected keys key s) := by
    rw [row,row,k.1,keep.1,byteView_read64,byteView_read64,m,mem,finalMemory]
    exact sep.unchanged _ _ 104#64 (by decide)
  exact next.trans h.pick.row_eq

theorem Accepted.row_eq (h : Accepted c keys key s)
    (sep : SearchSlots.Separate (s.regs.get .rsp) (Block.destination (reset (passed s)))) :
    row (accepted keys key s) = row s := by
  have w := h.search.run.walk
  have passedRow : row (passed s) = row s := by
    obtain ⟨_,_,m,sp,_⟩ := Spill.effect h.scale.live
    obtain ⟨k,mem,_⟩ := Rows.gate_frame .commitments s
    rw [passed,Spill.scaled,row,row,m,sp,k.1,mem]
  have last := w.before.effect h.search.start.zero
  have sp := h.search.start.reset_effect.2.1.1.trans
    (h.scale.keep.1.trans (Rows.gate_frame .commitments s).1.1)
  have rowLast := w.last.row_eq (by rw [last.1.1,sp,last.2.2.2.1]; exact sep)
  exact rowLast.trans (w.before.row_eq.trans
    (h.search.start.reset_effect.2.2.2.2.trans passedRow))

#print axioms Accepted.row_eq
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
