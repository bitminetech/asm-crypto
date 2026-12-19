import Proofs.BlsCoreVerifyPoint.RISCVPrologue
import Proofs.BlsCoreVerifyPoint.Frame
import Proofs.BlsCoreVerifyPoint.RISCVReturn
import Proofs.BlsXmd.RISCVExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)
open Crypto.Poly1305.RISCV64 (savedOffset)

def spills (a : CPU) := Crypto.HMACSHA256.ARM64.writeWords a.mem (a.reg 2#5 - 112#64)
  (fun i => a.reg (frameSlot i).register) 13

structure Exit (a s : CPU) : Prop where
  valid : (stackRegion (a.reg 2#5) 112).Valid
  stack : s.reg 2#5 = a.reg 2#5 - 128#64
  saved : Same (spills a) s.mem (stackRegion (a.reg 2#5) 112)
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4

variable {a s : CPU}

theorem Exit.saved_word (h : Exit a s) (i : Fin 13) :
    s.mem.read64 (a.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
      a.reg (frameSlot i.val).register := by
  refine (read64_eq_of_cells (n := Crypto.HMACSHA256.ARM64.writeWords a.mem (a.reg 2-112#64) (fun i => a.reg (frameSlot i).register) 13) _ ?_).trans ?_
  · intro j
    apply h.saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ h.valid _ (by
      change 8 * i.val+j.val < 112
      omega)
  · exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem Exit.restored (h : Exit a s) (i : Fin 13) :
    (returned s).reg (frameSlot i.val).register = a.reg (frameSlot i.val).register := by
  have eq := (restored_slots s h.stack).register _ (frameSlot_mem i)
  rw [(returned_effect s).2.2,savedOffset,frameSlot_index,BitVec.ofNat_add,
      ← BitVec.add_assoc, show a.reg 2#5 - 128#64 + BitVec.ofNat 64 16 = a.reg 2#5 - 112#64 by bv_omega] at eq
  exact eq.trans (h.saved_word i)

theorem Exit.abi (h : Exit a s) : BlsXmd.RISCV64.ABI a (returned s) := by
  refine ⟨⟨?_,?_⟩,?_,h.restored⟩
  · exact (Crypto.AES128CTR.RISCV64.run_keeps_register finish s 3#5 (by decide +kernel)).trans h.gp
  · exact (Crypto.AES128CTR.RISCV64.run_keeps_register finish s 4#5 (by decide +kernel)).trans h.tp
  · rw [(returned_effect s).2.1,h.stack]
    exact BitVec.sub_add_cancel _ _

theorem Exit.returned_pc (h : Exit a s) (aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1) :
    (returned s).pc = a.reg 1 := by
  have first : s.mem.read64 (a.reg 2#5 - 112#64 + 0#64) = a.reg 1 := h.saved_word ⟨0,by decide⟩
  rw [BitVec.add_zero] at first
  rw [returned_address,h.stack,show a.reg 2#5 - 128#64 + 16#64 = a.reg 2#5 - 112#64 by bv_omega,first,aligned]

#print axioms Exit.saved_word
#print axioms Exit.restored
#print axioms Exit.abi
#print axioms Exit.returned_pc

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
