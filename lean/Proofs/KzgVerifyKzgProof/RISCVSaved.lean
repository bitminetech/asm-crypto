import Proofs.KzgVerifyKzgProof.RISCVCapture
import Proofs.KzgVerifyKzgProof.Frame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {a s t : CPU} {base : Addr} {k : Stack}


def stack (s : CPU) : Stack := ⟨s.reg 2#5,112,0,4064⟩
def memory (s : CPU) : Arm64.Memory := s.mem
def start (s : CPU) := execute entryCode s

structure EntryRegs (l : Layout) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  settings : s.reg 10#5 = l.settings
  commitment : s.reg 11#5 = l.commitment
  z : s.reg 12#5 = l.z
  y : s.reg 13#5 = l.y
  proof : s.reg 14#5 = l.proof
  scratch : s.reg 15#5 = l.work
  valid : s.reg 16#5 = l.valid

open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.reg 2#5) 112).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 112 ≤ 4176;decide) room)

theorem spill_in (_room : (stack a).fits) : Within (stackRegion (a.reg 2#5) 112) (stack a).localFrame := by
  exact fun _ hit => hit

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.reg 2#5) 112) (stack a).full :=
  fun p hit => Stack.local_in room p (spill_in room p hit)

theorem saved_frame {l : Layout} {v : Input} (space : Space l v (stack a)) (h : Captured a s) :
    Trail l v (stack a) (memory a) (memory s) := by
  have room := space.room
  unfold memory
  refine Trail.stack space ?_ ?_
  · rw [h.memory]
    exact ⟨funext (writeWords_perm _ _ _ _),writeWords_canRead _ _ _ _⟩
  · intro p outside
    have away := fun hit => outside (spill_full room p hit)
    have distance := caller_outside_delta _ (spill_valid room) p away
    rw [h.memory]
    apply writeWords_outside
    exact Nat.le_trans (by decide : 8*13 ≤ 112) distance


def spills (a : CPU) := Crypto.HMACSHA256.ARM64.writeWords a.mem (a.reg 2#5 - 112#64)
  (fun i => a.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

theorem spill_kept (room : (stack a).fits) (e : Captured a s)
    (h : Unchanged (memory s) (memory t) (stack a).localFrame) :
    Unchanged (spills a) (memory t) (stackRegion (a.reg 2#5) 112) := by
  have unchanged := h.sub (spill_in room)
  unfold memory at unchanged
  rw [e.memory] at unchanged
  exact unchanged

#print axioms spill_valid
#print axioms spill_in
#print axioms spill_full
#print axioms saved_frame
#print axioms spill_kept

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
