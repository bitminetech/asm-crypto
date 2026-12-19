import Proofs.BlsFastVerify.RISCVCapture
import Proofs.BlsFastVerify.Trail

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def spills (a : CPU) := Crypto.HMACSHA256.ARM64.writeWords a.mem (a.reg 2#5 - 112#64)
  (fun i => a.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

def stack (s : CPU) : Stack := ⟨s.reg 2#5,304,0,4080⟩
def memory (s : CPU) : Arm64.Memory := s.mem
def start (s : CPU) := execute entryCode s

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}


open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.reg 2#5) 112).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 112 ≤ 4384;decide) room)

theorem spill_in (_room : (stack a).fits) : Within (stackRegion (a.reg 2#5) 112) (saved (stack a)) := by
  have eq : saved (stack a) = stackRegion (a.reg 2#5) 112 := by
    unfold saved Stack.localFrame
    rw [stackRegion_slice _ _ _ _ (by change 192 ≤ 304;decide)]
    rfl
  rw [eq]
  exact fun _ hit => hit

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.reg 2#5) 112) (stack a).full :=
  fun p hit => Stack.local_in room p (saved_local room (by change 192 ≤ 304;decide)
    p (spill_in room p hit))

theorem saved_frame (l : Layout) (room : (stack a).fits) (h : Captured a s) :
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


theorem spill_kept (room : (stack a).fits) (e : Captured a s)
    (h : Trail l (stack a) (memory s) (memory t)) :
    Unchanged (spills a) (memory t) (stackRegion (a.reg 2#5) 112) := by
  have unchanged := h.save.sub (spill_in room)
  unfold memory at unchanged
  rw [e.memory] at unchanged
  exact unchanged

#print axioms spill_valid
#print axioms spill_in
#print axioms spill_full
#print axioms saved_frame
#print axioms spill_kept

end Crypto.BlsFastVerify.RISCV64.Stages
