import Proofs.BlsFastAggregateVerifyCached.RISCVStack
import Proofs.BlsFastAggregateVerifyCached.RISCVCapture
import Proofs.BlsFastAggregateVerifyCached.Frame
import Proofs.BlsFastAggregateVerifyCached.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}


def memory (s : CPU) : Arm64.Memory := s.mem
def start (s : CPU) := execute entryCode s

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  key : s.reg 10#5 = l.table.keys
  indices : s.reg 11#5 = l.table.list.base
  cache : s.reg 12#5 = l.table.cache.base
  message : s.reg 13#5 = msg.region.base
  signature : s.reg 14#5 = l.signature
  work : s.reg 15#5 = l.scratch.base
  output : s.reg 16#5 = l.output


open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.reg 2#5) 112).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 112 ≤ 4480;decide) room)

theorem spill_in (room : (stack a).fits) : Within (stackRegion (a.reg 2#5) 112) (stack a).localFrame := by
  change Within _ (stackRegion (a.reg 2#5) 400)
  have h : regionSlice (stackRegion (a.reg 2#5) 400) 288 112 = stackRegion (a.reg 2#5) 112 := by
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [← h]
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ (Nat.le_trans
    (by change 400 ≤ 4480;decide) room)) (by change 288 + 112 ≤ 400;decide)

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.reg 2#5) 112) (stack a).full :=
  fun p hit => Stack.local_in room p (spill_in room p hit)

theorem saved_frame (room : (stack a).fits) (h : Captured a s) :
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

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
