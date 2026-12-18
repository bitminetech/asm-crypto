import Proofs.BlsHashToG2Point.RISCVRestore
import Proofs.BlsHashToG2Point.RISCVRelease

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

theorem Exit.readable (h : Exit l base sc c top a s) (p : Initial base sc g msg dst a) :
    ∀ slot ∈ frameSlots, (Access.read (s.reg 2 + savedOffset 0 slot) .double).permitted s.mem = true := by
  rw [h.stack]
  exact fun slot ok => retained_access h.frame.access _ (p.restore slot ok)

theorem leave_pair (p : Initial base sc g msg dst a) (q : Initial base sc g msg dst b)
    (left : Exit l base sc c top a s) (right : Exit l base sc c top b t) :
    ∃ e, List.length e = 15 ∧ Path l base top sc s e (returned s) ∧
      Path l base top sc t e (returned t) := by
  obtain ⟨e,eq,x,y⟩ := Wrapper.finish_paired s t left.pc right.pc
    (left.stack.trans right.stack.symm) left.ready.loaded right.ready.loaded
    left.ready.code right.ready.code (left.readable p) (right.readable q)
  exact ⟨e,eq,.wrapper left.ready x,.wrapper right.ready y⟩

#print axioms Exit.readable
#print axioms leave_pair

end Crypto.BlsHashToG2Point.RISCV64.Stages
