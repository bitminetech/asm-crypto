import Proofs.BlsPairingCheck.Input
import Proofs.BlsPairingCheck.Field
import Proofs.BlsMillerLoop.Alignment

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Layout where
  pairs : Word
  work : Word
  valid : Word
  count : Nat

def Layout.input (l : Layout) : Region := ⟨l.pairs,8 + 432*l.count⟩
def Layout.header (l : Layout) : Region := ⟨l.pairs,8⟩
def Layout.scratch (l : Layout) : Region := ⟨l.work,4608⟩
def Layout.output (l : Layout) : Region := ⟨l.valid,8⟩
def Layout.current (l : Layout) (i : Nat) := l.pairs + BitVec.ofNat 64 (8 + 432*i)
def Layout.entry (l : Layout) (i : Nat) : Region := ⟨l.current i,432⟩
def Layout.temp (l : Layout) := l.work + 576#64
def Layout.queue (l : Layout) := l.work + 1152#64
def Layout.pool (l : Layout) := l.work + 3456#64
def Layout.row (l : Layout) (i : Nat) := BlsMillerLoop.addr l.queue i
def Layout.loop (l : Layout) (k : Nat) : BlsMillerLoop.Buffers := ⟨l.temp,l.queue,k,l.pool⟩

structure Frame (l : Layout) (stack : Region) : Prop where
  input : l.input.Valid
  scratch : l.scratch.Valid
  output : l.output.Valid
  stackValid : stack.Valid
  inputWork : l.input.Disjoint l.scratch
  inputOut : l.input.Disjoint l.output
  outputWork : l.output.Disjoint l.scratch
  inputStack : stack.Disjoint l.input
  scratchStack : stack.Disjoint l.scratch
  outputStack : stack.Disjoint l.output
  pairsAligned : l.pairs.toNat % 8 = 0
  workAligned : l.work.toNat % 8 = 0
  validAligned : l.valid.toNat % 8 = 0

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

theorem Layout.start (l : Layout) : l.current 0 = l.pairs + 8#64 := rfl

theorem Layout.next (l : Layout) (i : Nat) : l.current (i+1) = l.current i + 432#64 := by
  rw [current,current,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

theorem Frame.count_lt (v : Frame l s) : l.count < 2^64 := by
  have h : l.pairs.toNat + (8 + 432*l.count) ≤ 2^64 := v.input
  omega

theorem Frame.header (v : Frame l s) : l.header.Valid := by
  have h : l.pairs.toNat + (8 + 432*l.count) ≤ 2^64 := v.input
  change l.pairs.toNat + 8 ≤ 2^64
  omega

theorem Layout.header_in (l : Layout) : Within l.header l.input := by
  intro p h
  exact ⟨h.1,lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.le_add_right 8 _) _)⟩

theorem Frame.entry (v : Frame l s) (hi : i < l.count) : (l.entry i).Valid :=
  slice_valid l.input (8 + 432*i) 432 v.input (by change _ ≤ 8+432*l.count;omega) (by decide)

theorem Frame.inside (v : Frame l s) (hi : i < l.count) : Within (l.entry i) l.input :=
  slice_inside l.input (8+432*i) 432 v.input (by change _ ≤ 8+432*l.count;omega) (by decide)

theorem Frame.current_aligned (v : Frame l s) (i : Nat) : (l.current i).toNat % 8 = 0 :=
  aligned_plus v.pairsAligned (show (8+432*i)%8 = 0 by omega)

theorem Frame.row_aligned (v : Frame l s) (i : Nat) : (l.row i).toNat % 8 = 0 :=
  aligned_plus (aligned_plus v.workAligned (by decide : 1152%8 = 0)) (show (576*i)%8 = 0 by omega)

theorem Frame.loop_aligned (v : Frame l s) (k : Nat) : BlsMillerLoop.Aligned (l.loop k) :=
  ⟨aligned_plus v.workAligned (by decide : 576%8 = 0),
   aligned_plus v.workAligned (by decide : 1152%8 = 0),
   aligned_plus v.workAligned (by decide : 3456%8 = 0)⟩

#print axioms Layout.start
#print axioms Layout.next
#print axioms Frame.count_lt
#print axioms Frame.header
#print axioms Layout.header_in
#print axioms Frame.entry
#print axioms Frame.inside
#print axioms Frame.current_aligned
#print axioms Frame.row_aligned
#print axioms Frame.loop_aligned

end Crypto.BlsPairingCheck
