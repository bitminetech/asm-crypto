import Proofs.BlsFastAggregateVerifyCached.X86Stack
import Proofs.BlsFastAggregateVerifyCached.X86Capture
import Proofs.BlsFastAggregateVerifyCached.Frame
import Proofs.BlsFastAggregateVerifyCached.X86Gate
import Proofs.BlsHashToG2Point.X86Push

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}


def memory (s : Cpu) : Arm64.Memory := byteView s.mem
def start (s : Cpu) := execute entryCode s

structure EntryRegs (l : Layout) (msg : Input l.hash l.msg) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  key : s.regs.get .rdi = l.table.keys
  indices : s.regs.get .rsi = l.table.list.base
  cache : s.regs.get .rdx = l.table.cache.base
  message : s.regs.get .rcx = msg.region.base
  signature : s.regs.get .r8 = l.signature
  work : s.regs.get .r9 = l.scratch.base
  output : s.mem.readSize .q (s.regs.get .rsp + 8#64) = l.output
  live : s.ms = none

open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlice)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside pushedMemory)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

theorem spill_valid (room : (stack a).fits) : (stackRegion (a.regs.get .rsp) 48).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by change 48 ≤ 4152;decide) room)

theorem spill_in (room : (stack a).fits) : Within (stackRegion (a.regs.get .rsp) 48) (stack a).localFrame := by
  change Within _ (stackRegion (a.regs.get .rsp) 376)
  have h : regionSlice (stackRegion (a.regs.get .rsp) 376) 328 48 = stackRegion (a.regs.get .rsp) 48 := by
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [← h]
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ (Nat.le_trans
    (by change 376 ≤ 4152;decide) room)) (by change 328 + 48 ≤ 376;decide)

theorem spill_full (room : (stack a).fits) : Within (stackRegion (a.regs.get .rsp) 48) (stack a).full :=
  fun p hit => Stack.local_in room p (spill_in room p hit)

theorem saved_frame (room : (stack a).fits) (h : Captured a s) :
    Frame (stack a) (memory a) (memory s) := by
  unfold memory
  refine ⟨?_,?_⟩
  · exact byte_retained _ _
  · intro p outside
    have away := fun hit => outside (spill_full room p hit)
    have bound := caller_outside_delta _ (spill_valid room) p away
    have cell := frame_saved_outside .entry a p bound
    rw [frame_saved_memory] at cell
    change some (none,s.mem.read p) = some (none,a.mem.read p)
    rw [h.memory,cell]


theorem spill_kept (room : (stack a).fits) (e : Captured a s)
    (h : Unchanged (memory s) (memory t) (stack a).localFrame) :
    Unchanged (byteView (pushedMemory a 6)) (memory t) (stackRegion (a.regs.get .rsp) 48) := by
  have unchanged := h.sub (spill_in room)
  unfold memory at unchanged
  rw [e.memory] at unchanged
  exact unchanged

#print axioms spill_valid
#print axioms spill_in
#print axioms spill_full
#print axioms saved_frame
#print axioms spill_kept

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
