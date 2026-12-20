import Proofs.KzgVerifyKzgProof.ARMCapture
import Proofs.KzgVerifyKzgProof.Frame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {a s t : State} {base : Address} {k : Stack}


def stack (s : State) : Stack := ⟨s.sp,96,0,3952⟩
def memory (s : State) : Arm64.Memory := s.mem
def start (s : State) := captured s

structure EntryRegs (l : Layout) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  settings : s.readReg64 .x0 = l.settings
  commitment : s.readReg64 .x1 = l.commitment
  z : s.readReg64 .x2 = l.z
  y : s.readReg64 .x3 = l.y
  proof : s.readReg64 .x4 = l.proof
  scratch : s.readReg64 .x5 = l.work
  valid : s.readReg64 .x6 = l.valid
  live : s.status = .Running

open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)
open Crypto.HMACSHA256.ARM64 (frameMem)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.sp) 96).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 96 ≤ 4048;decide) room)

theorem spill_in (_room : (stack a).fits) : Within (stackRegion (a.sp) 96) (stack a).localFrame := by
  exact fun _ hit => hit

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.sp) 96) (stack a).full :=
  fun p hit => Stack.local_in room p (spill_in room p hit)

theorem saved_frame {l : Layout} {v : Input} (space : Space l v (stack a)) (h : CaptureFacts a s) :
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
    exact distance


theorem spill_kept (room : (stack a).fits) (e : CaptureFacts a s)
    (h : Unchanged (memory s) (memory t) (stack a).localFrame) :
    Unchanged (frameMem a 96#64) (memory t) (stackRegion (a.sp) 96) := by
  have unchanged := h.sub (spill_in room)
  unfold memory at unchanged
  rw [e.memory] at unchanged
  exact unchanged

#print axioms spill_valid
#print axioms spill_in
#print axioms spill_full
#print axioms saved_frame
#print axioms spill_kept

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
