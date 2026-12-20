import Proofs.BlsFastAggregateVerifyCached.ARMStack
import Proofs.BlsFastAggregateVerifyCached.ARMCapture
import Proofs.BlsFastAggregateVerifyCached.Frame
import Proofs.BlsFastAggregateVerifyCached.ARMGate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}


def memory (s : State) : Arm64.Memory := s.mem
def start (s : State) := captured s

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  key : s.readReg64 .x0 = l.table.keys
  indices : s.readReg64 .x1 = l.table.list.base
  cache : s.readReg64 .x2 = l.table.cache.base
  message : s.readReg64 .x3 = msg.region.base
  signature : s.readReg64 .x4 = l.signature
  work : s.readReg64 .x5 = l.scratch.base
  output : s.readReg64 .x6 = l.output
  live : s.status = .Running

open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)
open Crypto.HMACSHA256.ARM64 (frameMem)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.sp) 96).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 96 ≤ 4352;decide) room)

theorem spill_in (room : (stack a).fits) : Within (stackRegion (a.sp) 96) (stack a).localFrame := by
  change Within _ (stackRegion (a.sp) 384)
  have h : regionSlice (stackRegion (a.sp) 384) 288 96 = stackRegion (a.sp) 96 := by
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [← h]
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ (Nat.le_trans
    (by change 384 ≤ 4352;decide) room)) (by change 288 + 96 ≤ 384;decide)

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.sp) 96) (stack a).full :=
  fun p hit => Stack.local_in room p (spill_in room p hit)

theorem saved_frame (room : (stack a).fits) (h : CaptureFacts a s) :
    Frame (stack a) (memory a) (memory s) := by
  unfold memory
  refine ⟨?_,?_⟩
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

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
