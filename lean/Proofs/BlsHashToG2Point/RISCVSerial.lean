import Proofs.BlsHashToG2Point.RISCVOutcome

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : CPU} {e f : List (List Access)}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)

inductive Serial (base : BitVec 64) (sc : BorrowScope) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) :
    CPU → List (List Access) → CPU → Prop where
  | finish {a s t e f} (body : Body base sc g msg dst a e s)
      (release : Path l base top sc s f t) : Serial base sc g msg dst a (e ++ f) t

theorem serial_pair (p : Initial base sc g msg dst a) (q : Initial base sc g msg dst b) (ram : CofactorSpace l base top sc) (aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1) (alignedB : b.reg 1 &&& ~~~(1#64) = b.reg 1) :
    ∃ u v e, List.length e ≤ 31 + g.plan.workerCost + suffixBound + 15 ∧
      Serial base sc g msg dst a e u ∧ Serial base sc g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨s,t,e,n,x,y⟩ := body_pair p q ram
  have left := x.exit p
  have right := y.exit q
  obtain ⟨f,k,i,j⟩ := leave_pair p q left right
  refine ⟨_,_,e ++ f,?_,.finish x i,.finish y j,left.outcome p aligned,right.outcome q alignedB⟩
  rw [List.length_append,k]
  exact Nat.add_le_add_right n _

#print axioms serial_pair

end Crypto.BlsHashToG2Point.RISCV64.Stages
