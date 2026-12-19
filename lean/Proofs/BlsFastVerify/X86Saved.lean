import Proofs.BlsFastVerify.X86Capture
import Proofs.BlsFastVerify.Trail
import Proofs.BlsHashToG2Point.X86Push

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

def stack (s : Cpu) : Stack := ⟨s.regs.get .rsp,248,8,3768⟩
def memory (s : Cpu) : Arm64.Memory := byteView s.mem
def start (s : Cpu) := execute entryCode s

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}


open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside pushedMemory)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.regs.get .rsp) 48).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 48 ≤ 4024;decide) room)

theorem spill_in (room : (stack a).fits) : Within (stackRegion (a.regs.get .rsp) 48) (saved (stack a)) := by
  have eq : saved (stack a) = stackRegion (a.regs.get .rsp) 56 := by
    unfold saved Stack.localFrame
    rw [stackRegion_slice _ _ _ _ (by change 192 ≤ 248;decide)]
    rfl
  rw [eq]
  have h : regionSlice (stackRegion (a.regs.get .rsp) 56) 8 48 = (stackRegion (a.regs.get .rsp) 48) := by
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [← h]
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ (Nat.le_trans
    (by change 56 ≤ 4024;decide) room)) (by change 8 + 48 ≤ 56;decide)

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.regs.get .rsp) 48) (stack a).full :=
  fun p hit => Stack.local_in room p (saved_local room (by change 192 ≤ 248;decide)
    p (spill_in room p hit))

theorem saved_frame (l : Layout) (room : (stack a).fits) (h : Captured a s) :
    Effect l (stack a) (memory a) (memory s) := by
  unfold memory
  refine ⟨?_,?_⟩
  · exact byte_retained _ _
  · intro p _ _ outside
    have away := fun hit => outside (spill_full room p hit)
    have bound := caller_outside_delta _ (spill_valid room) p away
    have cell := frame_saved_outside .entry a p bound
    rw [frame_saved_memory] at cell
    change some (none,s.mem.read p) = some (none,a.mem.read p)
    rw [h.memory,cell]


theorem spill_kept (room : (stack a).fits) (e : Captured a s)
    (h : Trail l (stack a) (memory s) (memory t)) :
    Unchanged (byteView (pushedMemory a 6)) (memory t) (stackRegion (a.regs.get .rsp) 48) := by
  have unchanged := h.save.sub (spill_in room)
  unfold memory at unchanged
  rw [e.memory] at unchanged
  exact unchanged

#print axioms spill_valid
#print axioms spill_in
#print axioms spill_full
#print axioms saved_frame
#print axioms spill_kept

end Crypto.BlsFastVerify.X86_64.Stages
