import Proofs.AES128GCMAE.RISCVEntry

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_slot caller_return_stack caller_return_pc caller_return_memory
  frameSlotAddress savedOffset savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlot_mem aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)

def wrapperReturn (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute wrapperLeaveCode s
def executeReject (s : CPU) : CPU := wrapperReturn (wrapperGuard s)

theorem wrapper_saved_base (s : CPU) : savedBase s = wrapperStack s + 816#64 := by
  unfold savedBase wrapperStack reservedStack
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

structure WrapperReturnResult (s ready out : CPU) : Prop where
  status : out.reg 10#5 = ready.reg 10#5
  stack : out.reg 2#5 = s.reg 2#5
  link : out.pc = s.reg 1#5
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : out.mem = ready.mem

private theorem wrapper_leave_status (s : CPU) : (wrapperReturn s).reg 10#5 = s.reg 10#5 := by
  have shape : wrapperReturn s = Crypto.Poly1305.RISCV64.execute (callerLeave 816) s := wrapper_leave_effect s
  rw [shape]
  let code := (callerLeave 816).map Op.core
  change (runDecoded code s).reg 10#5 = s.reg 10#5
  apply run_keeps_register
  have unchanged : code.all (fun op => decide (op.registerTarget ≠ some 10#5)) = true := by decide +kernel
  intro op member
  exact of_decide_eq_true (List.all_eq_true.mp unchanged op member)

attribute [local irreducible] wrapperReturn Crypto.Poly1305.RISCV64.execute

set_option maxRecDepth 8192 in
theorem wrapper_return_effect (s ready : CPU) (stack : ready.reg 2#5 = wrapperStack s)
    (ret : (s.reg 1#5).toNat % 2 = 0)
    (frame : ∀ (i : Fin 13) (j : Fin 8),
      let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ready.mem.cells p = (wrapperSavedMemory s).cells p) :
    WrapperReturnResult s ready (wrapperReturn ready) := by
  have status := wrapper_leave_status ready
  have saved (i : Fin 13) : ready.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register :=
    (read64_eq_of_cells _ (frame i)).trans (writeWords_word _ _ _ _ i.val i.isLt (by decide))
  have popBase : ready.reg 2#5 + 816#64 = savedBase s := by rw [stack, wrapper_saved_base]
  have code : wrapperReturn ready = Crypto.Poly1305.RISCV64.execute (callerLeave 816) ready := by
    simpa only [wrapperReturn] using wrapper_leave_effect ready
  have outSP := caller_return_stack 816 ready
  have outPC := caller_return_pc 816 ready
  have outMemory := caller_return_memory 816 ready
  have outSaved (i : Fin 13) := caller_return_slot 816 ready _ (frameSlot_mem i)
  rw [code] at status ⊢
  generalize Crypto.Poly1305.RISCV64.execute (callerLeave 816) ready = out at status outSP outPC outMemory outSaved ⊢
  refine ⟨status, ?_, ?_, ?_, outMemory⟩
  · rw [outSP, stack]
    exact BitVec.sub_add_cancel _ _
  · rw [outPC, show BitVec.ofNat 64 816 = 816#64 from rfl, popBase]
    have link : ready.mem.read64 (savedBase s + 0#64) = s.reg 1#5 := saved 0
    rw [BitVec.add_zero] at link
    rw [link]
    exact aligned_link _ ret
  · intro i
    rw [outSaved i, frameSlotAddress, savedOffset, frameSlot_index, BitVec.ofNat_add,
      ← BitVec.add_assoc, show BitVec.ofNat 64 816 = 816#64 from rfl, popBase]
    exact saved i

structure WrapperRejectionResult (s out : CPU) : Prop where
  status : out.reg 10#5 = 1#64
  stack : out.reg 2#5 = s.reg 2#5
  link : out.pc = s.reg 1#5
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  frame : ∀ p, 104 ≤ (p - savedBase s).toNat → out.mem.cells p = s.mem.cells p

theorem wrapper_reject_effect (base : BitVec 64) (s : CPU) (pc : s.pc = wrapperPC base 0)
    (fields : WrapperHeaderRead s) (link : (s.reg 1#5).toNat % 2 = 0)
    (short : (wrapperOutputCapacity s).toNat < 40 + (wrapperInputCount s).toNat) :
    (wrapperGuard s).pc = wrapperPC base 0x244 ∧ WrapperRejectionResult s (executeReject s) := by
  let ready := wrapperGuard s
  obtain ⟨guard, branch⟩ := wrapper_guard_effect base s pc fields
  have rejected : ready.pc = wrapperPC base 0x244 := by rw [show ready.pc = _ from branch, if_pos short]
  have effect := wrapper_return_effect s ready guard.stack link (fun _ _ => by rw [guard.memory])
  refine ⟨rejected, effect.status.trans guard.status, effect.stack, effect.link, effect.registers, ?_⟩
  intro p away
  change (wrapperReturn ready).mem.cells p = _
  rw [effect.memory, guard.memory]
  exact writeWords_outside _ _ _ _ _ away

end Crypto.AES128GCMAE.RISCV64
