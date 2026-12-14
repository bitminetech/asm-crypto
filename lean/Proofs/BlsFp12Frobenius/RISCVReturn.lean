import Proofs.BlsFp12Frobenius.RISCVLoop

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase savedOffset frameSlotAddress align_link caller_return_pc
  caller_return_stack caller_return_memory caller_return_slot)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul (values element whole)

structure Return (initial out : CPU) : Prop where
  value : values out.mem (output initial) = reference (element initial.mem (input initial))
  pc : out.pc = initial.reg 1#5
  sp : out.reg 2#5 = initial.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = initial.reg r
  status : out.reg 10#5 = 0#64
  frame : ∀ p, ¬(stack initial).Contains p → ¬(whole (output initial)).Contains p → out.mem.cells p = initial.mem.cells p

def Transcript {base : Addr} (c : Invocation base) (events : List (List Observation)) : Prop :=
  ∃ s before, LoopPosition base c.cpu s 6 ∧ LoopTrace c 6 s before ∧ events = before ++ observations leave s

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem linked_return {base : Addr} (c : Invocation base) :
    ∃ out events, Path base c.cpu events out ∧ Return c.cpu out ∧ Transcript c events := by
  obtain ⟨s, body, linked, before, trace⟩ := loop_complete c
  let out := run leave s
  have leavePC : s.pc = base + 130#64 := before.pc
  have leaveExec := local_fragment c linked fragments_checked.2.2.2.2.2.2.2.2.2 leavePC
    (leave_grants c linked before.pointers.work)
  have finish : out = Crypto.Poly1305.RISCV64.execute (callerLeave 96) s := run_caller _ _
  have frameAddress : s.reg 2#5 + 96#64 = savedBase c.cpu := by
    rw [before.pointers.work, savedBase, scratch]
    bv_omega
  have reload (i : Fin 13) :
      s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (frameSlot i.val).register := by
    apply Eq.trans _ (writeWords_word c.cpu.mem (savedBase c.cpu) (fun j => c.cpu.reg (frameSlot j).register) 13
      i.val i.isLt (by decide))
    apply read64_eq_of_cells
    intro j
    apply before.saved
    rw [← show (spill c.cpu).base = savedBase c.cpu from spill_base _, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (spill_valid c) _ (by
      change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
  have finalMem : out.mem = s.mem := by rw [finish, caller_return_memory]
  refine ⟨out, _, linked.append leaveExec, ⟨?_, ?_, ?_, ?_, ?_, (run_keeps_register leave s 10#5 (by decide +kernel)).trans (before.status (by decide)), ?_⟩, s, body, before, trace, rfl⟩
  · rw [finalMem]
    exact before.pref.reference c.reduced
  · rw [finish, caller_return_pc, frameAddress]
    have h := reload (0 : Fin 13)
    change s.mem.read64 (savedBase c.cpu + 0#64) = c.cpu.reg 1#5 at h
    rw [BitVec.add_zero] at h
    rw [h]
    exact align_link _ c.returnAligned
  · rw [finish, caller_return_stack, before.pointers.work, scratch]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr i.isLt, rfl⟩
    rw [finish, caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, frameAddress]
    exact reload i
  · intro r h
    exact ((fragments_keep s r h).2.2.2.2.2.2.2.2).trans (before.platform r h)
  · rw [finalMem]
    exact before.pref.outside

end Crypto.BlsFp12Frobenius.RISCV64
