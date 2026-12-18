import Proofs.BlsHashToG2Point.RISCVLeave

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

structure Outcome (l : Layout) (a s : CPU) : Prop where
  answer : Answer l s.mem (s.reg 10#5)
  frame : Footprint l (a.reg 2) 3088 a.mem s.mem (if s.reg 10#5 = 0#64 then .success else .failure)
  failure : l.work.Disjoint (BlsG2Double.pointRegion l.point) →
    s.reg 10#5 ≠ 0#64 → Same a.mem s.mem (BlsG2Double.pointRegion l.point)
  abi : BlsXmd.RISCV64.ABI a s
  returned : s.pc = a.reg 1

theorem Exit.abi (h : Exit l base sc c top a s) (p : Initial base sc g msg dst a) :
    BlsXmd.RISCV64.ABI a (returned s) := by
  refine ⟨⟨?_,?_⟩,?_,h.restored p⟩
  · exact (Crypto.AES128CTR.RISCV64.run_keeps_register finish s 3#5 (by decide +kernel)).trans h.gp
  · exact (Crypto.AES128CTR.RISCV64.run_keeps_register finish s 4#5 (by decide +kernel)).trans h.tp
  · rw [(returned_effect s).2.1,show s.reg 2#5 = top from h.stack,p.topEq]
    exact BitVec.sub_add_cancel _ _

theorem Exit.outcome (h : Exit l base sc c top a s) (p : Initial base sc g msg dst a) (aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1) :
    Outcome l a (returned s) := by
  obtain ⟨value,_,memory⟩ := returned_effect s
  refine ⟨?_,?_,?_,h.abi p,?_⟩
  · rw [memory,value];exact h.answer
  · rw [memory,value];exact h.frame
  · rw [memory,value];exact h.failure p
  · have first : s.mem.read64 (top + 0#64) = a.reg 1 := h.saved_word p 0
    rw [returned_address,show s.reg 2#5 = top from h.stack,first,aligned]

#print axioms Exit.abi
#print axioms Exit.outcome

end Crypto.BlsHashToG2Point.RISCV64.Stages
