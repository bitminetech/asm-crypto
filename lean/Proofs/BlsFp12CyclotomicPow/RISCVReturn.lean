import Proofs.BlsFp12CyclotomicPow.RISCVEntryReplay

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_slot caller_return_stack caller_return_pc caller_return_memory
  savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Returned (start before out : CPU) : Prop where
  pc : out.pc = start.reg 1#5
  sp : out.reg 2#5 = start.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = start.reg (frameSlot i.val).register
  memory : out.mem = before.mem

theorem saved_word {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s) (i : Fin 13) :
    s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
  have same : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (savedMemory c.cpu).read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells _
    intro j
    apply ctx.saved
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (savedArea_valid c) _ (by
      change 8 * i.val + j.val < 112
      have := i.isLt
      have := j.isLt
      omega)
  rw [same]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem returned {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (sp : s.reg 2#5 = (savedArea c.cpu).base) :
    Returned c.cpu s (execute restoreFrame s) := by
  rw [restoreFrame, execute_core]
  have one (i : Fin 13) : ((Crypto.Poly1305.RISCV64.execute (callerLeave 0) s).reg (frameSlot i.val).register) =
      c.cpu.reg (frameSlot i.val).register := by
    have inFrame : frameSlot i.val ∈ frameSlots := by
      exact (show ∀ j : Fin 13, frameSlot j.val ∈ frameSlots by decide +kernel) i
    rw [caller_return_slot _ _ _ inFrame, frameSlotAddress, savedOffset, sp, frameSlot_index]
    simpa using saved_word c ctx i
  refine ⟨?_, ?_, one, caller_return_memory _ _⟩
  · rw [caller_return_pc]
    have index : (frameSlot 0).register = 1#5 := by decide
    have slot := saved_word c ctx ⟨0, by decide⟩
    change s.mem.read64 ((savedArea c.cpu).base + 0#64) = c.cpu.reg 1#5 at slot
    rw [BitVec.add_zero] at slot
    change s.mem.read64 (s.reg 2#5 + 0#64) &&& ~~~(1#64) = _
    rw [sp, BitVec.add_zero, slot]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.alignedReturn
  · rw [caller_return_stack, sp, savedArea_base]
    change c.cpu.reg 2#5 - 112#64 + 112#64 = _
    bv_omega

theorem return_run {base : Addr} (c : Invocation base) (s : CPU) (ctx : Context c.cpu s)
    (sp : s.reg 2#5 = (savedArea c.cpu).base)
    (pc : s.pc = c.cpu.pc + 0x5e#64 ∨ s.pc = c.cpu.pc + 0xd0#64) :
    Path c.cpu s (observations restoreFrame s) (execute restoreFrame s) ∧ Returned c.cpu s (execute restoreFrame s) := by
  have windows : SizedWindows 112 [2] [] s := by
    refine ⟨?_, by simp⟩
    intro r member i aligned fits
    obtain rfl : r = 2#5 := by simpa using member
    rw [sp, spilled_offset]
    exact ctx.grants _ (c.readStack _ (by omega) (by change 2528 + i + 8 ≤ 2640; omega))
  have releases := frame_grants windows frame_checks.2.2.2.2.2.2.2.1
  have finishes : DataGrants (finish.map .core) (execute (release.map .core) s) :=
    frame_grants ⟨by simp, by simp⟩ frame_checks.2.2.2.2.2.2.2.2
  have data : DataGrants restoreFrame s := by
    have split : restoreFrame = release.map .core ++ finish.map .core := rfl
    rw [split, data_append]
    exact ⟨releases, finishes⟩
  rcases pc with atEarly | atLate
  · have path := fragment_observations frame_checks.2.2.2.1 atEarly (ctx.placed c) data
    exact ⟨path, returned c ctx sp⟩
  · have path := fragment_observations frame_checks.2.2.2.2.1 atLate (ctx.placed c) data
    exact ⟨path, returned c ctx sp⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
