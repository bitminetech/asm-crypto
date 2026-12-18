import Proofs.BlsHashToG2Point.RISCVExit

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

theorem Exit.saved_word (h : Exit l base sc c top a s) (p : Initial base sc g msg dst a) (i : Fin 13) :
    s.mem.read64 (top + BitVec.ofNat 64 (8 * i.val)) = a.reg (frameSlot i.val).register := by
  have saved := h.saved
  rw [p.capture.memory] at saved
  rw [p.topEq]
  have small := p.inputs.room.narrow (by decide : 112 ≤ 3088)
  refine (read64_eq_of_cells (n := Crypto.HMACSHA256.ARM64.writeWords a.mem (a.reg 2-112#64) (fun i => a.reg (frameSlot i).register) 13) _ ?_).trans ?_
  · intro j
    apply saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ small.stack _ (by
      change 8 * i.val+j.val < 112
      omega)
  · unfold savedAt
    exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem Exit.restored (h : Exit l base sc c top a s) (p : Initial base sc g msg dst a) (i : Fin 13) :
    (returned s).reg (frameSlot i.val).register = a.reg (frameSlot i.val).register := by
  have eq := (restored_slots s h.stack).register _ (frameSlot_mem i)
  rw [(returned_effect s).2.2,savedOffset,frameSlot_index,Nat.zero_add] at eq
  exact eq.trans (h.saved_word p i)

#print axioms Exit.saved_word
#print axioms Exit.restored

end Crypto.BlsHashToG2Point.RISCV64.Stages
