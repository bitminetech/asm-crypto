import Proofs.BlsG2Decode.RISCVCopy
import Proofs.BlsG2Decode.RISCVRouting
import Proofs.BlsG2Decode.Stack
import Proofs.BlsG2Uncompress.PointMemory

import Proofs.AES128CTR.RISCV64PublicFragment

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (runDecoded observations public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside copyWords)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG2Uncompress (copy_point_value)

theorem point_slot (s : CPU) : pointSlot s = Core.riscv.slot (s.reg 2#5) .point := rfl

theorem flag_slot (s : CPU) : flagSlot s = Core.riscv.slot (s.reg 2#5) .flag := rfl

theorem copy_args_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (dst : s.reg 18#5 = t.reg 18#5) : observations copyArgs s = observations copyArgs t := by
  have flow : PublicFlow [2#5,18#5,0#5] s t := ⟨pc, fun r h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact sp
    · exact dst
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm⟩
  exact (public_fragment (ops := copyArgs) (selected := []) (by decide +kernel) flow).1

def published (s : CPU) := copyLoop (runDecoded copyArgs s) 36

structure Published (s t : CPU) (base : Addr) : Prop where
  next : t.pc = base + 80#64
  stack : t.reg 2 = s.reg 2
  point : readPoint t.mem (s.reg 18) = readPoint s.mem (s.reg 2)
  memory : t.mem = copyWords s.mem (s.reg 18) (s.reg 2) 36

theorem publish {base : Addr} (s : CPU) (pc : s.pc = base + 54#64)
    (src : (copiedRegion (s.reg 2) 36).Valid)
    (dst : (copiedRegion (s.reg 18) 36).Valid)
    (apart : (copiedRegion (s.reg 18) 36).Disjoint (copiedRegion (s.reg 2) 36)) :
    Published s (published s) base := by
  obtain ⟨here, source, destination, count, memory, regs⟩ := copy_args s
  have loop := copy_loop _ count (by rw [source]; exact src) (by rw [destination]; exact dst)
    (by rw [source, destination]; exact apart) 36 (by decide)
  have written : (published s).mem = copyWords s.mem (s.reg 18) (s.reg 2) 36 := by
    rw [published, loop.memory, memory, destination, source]
  refine ⟨?_, ?_, ?_, written⟩
  · rw [published, loop.pc, if_pos rfl, here, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · exact (loop.registers 2 (by decide) (by decide) (by decide) (by decide)).trans
      (regs 2 (by decide) (by decide) (by decide))
  · rw [written, copy_point_value]

#print axioms point_slot
#print axioms flag_slot
#print axioms copy_args_public
#print axioms publish

end Crypto.BlsG2Decode.RISCV64
