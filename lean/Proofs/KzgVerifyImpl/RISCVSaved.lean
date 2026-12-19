import Proofs.KzgVerifyImpl.RISCVFlow

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}


open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

open Crypto.HMACSHA256.RISCV64 (frameSlot)

def spills (a : CPU) := Crypto.HMACSHA256.ARM64.writeWords a.mem (a.reg 2#5 - 112#64)
  (fun i => a.reg (frameSlot i).register) 13

theorem spill_valid (room : Space l (stack a)) : (stackRegion (a.reg 2#5) 112).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 112 ≤ 4064;decide) room.room)

theorem spill_in (_room : Space l (stack a)) : Within (stackRegion (a.reg 2#5) 112) (stack a).localFrame := by
  exact fun _ hit => hit

theorem spill_full (room : Space l (stack a)) : Within (stackRegion (a.reg 2#5) 112) (stack a).full :=
  fun p hit => Stack.local_in room.room p (spill_in room p hit)

theorem saved_frame (room : Space l (stack a)) (h : Captured a s) :
    Effect l (stack a) (memory a) (memory s) := by
  unfold memory
  refine ⟨?_,?_⟩
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p _ _ outside
    have away := fun hit => outside (spill_full room p hit)
    have distance := caller_outside_delta _ (spill_valid room) p away
    rw [h.memory]
    apply writeWords_outside
    exact Nat.le_trans (by decide : 8*13 ≤ 112) distance


theorem spill_kept (room : Space l (stack a)) (e : Captured a s)
    (h : Trail l (stack a) (memory s) (memory t)) :
    Unchanged (spills a) (memory t) (stackRegion (a.reg 2#5) 112) := by
  have unchanged := h.saved.sub (spill_in room)
  unfold memory at unchanged
  rw [e.memory] at unchanged
  exact unchanged

#print axioms spill_valid
#print axioms spill_in
#print axioms spill_full
#print axioms saved_frame
#print axioms spill_kept

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
