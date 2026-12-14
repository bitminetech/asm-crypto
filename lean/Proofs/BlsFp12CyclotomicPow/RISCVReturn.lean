import Proofs.BlsFp12CyclotomicPow.RISCVPlatform
import Proofs.BlsFp12CyclotomicPow.RISCVEntryReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2500000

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
  saved : ∀ i : Fin 5, out.reg (savedRegister i.val) = start.reg (savedRegister i.val)
  status : out.reg 10#5 = 0#64
  memory : out.mem = before.mem

theorem saved_word {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s) (i : Fin 5) :
    s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (savedRegister i.val) := by
  have same : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (savedMemory c.cpu).read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells _
    intro j
    apply ctx.saved
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (savedArea_valid c) _ (by
      change 8 * i.val + j.val < 48
      have := i.isLt
      have := j.isLt
      omega)
  rw [same]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem restored_all {base : Addr} {c : Invocation base} {s out : CPU} {events}
    (h : Returned c.cpu s out) (path : Path c.cpu c.cpu events out) (i : Fin 13) :
    out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register := by
  fin_cases i
  · exact h.saved 0
  · exact path.fixed 8 (by decide)
  · exact h.saved 1
  · exact h.saved 2
  · exact h.saved 3
  · exact h.saved 4
  all_goals apply path.fixed; decide

theorem returned {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (sp : s.reg 2#5 = (scratch c.cpu).base) :
    Returned c.cpu s (execute restoreFrame s) := by
  have word (i : Fin 5) :
      s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (576 + 8 * i.val)) = c.cpu.reg (savedRegister i.val) := by
    have address : s.reg 2#5 + 576#64 = (savedArea c.cpu).base := by
      rw [sp,scratch_base,savedArea_base]
      bv_omega
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, address]
    exact saved_word c ctx i
  have link : s.mem.read64 (s.reg 2#5 + 576#64) = c.cpu.reg 1#5 := word 0
  have a : s.mem.read64 (s.reg 2#5 + 584#64) = c.cpu.reg 9#5 := word 1
  have b : s.mem.read64 (s.reg 2#5 + 592#64) = c.cpu.reg 18#5 := word 2
  have d : s.mem.read64 (s.reg 2#5 + 600#64) = c.cpu.reg 19#5 := word 3
  have e : s.mem.read64 (s.reg 2#5 + 608#64) = c.cpu.reg 20#5 := word 4
  have stack : s.reg 2#5 + 624#64 = c.cpu.reg 2#5 := by rw [sp,scratch_base,BitVec.sub_add_cancel]
  refine ⟨?_,?_,?_,?_,rfl⟩
  all_goals try (intro i; fin_cases i)
  all_goals
    simp (config := {decide := true}) [restoreFrame,execute,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,Crypto.RISCV64.memory_put,
      Crypto.RISCV64.reg_zero,Crypto.RISCV64.Width.load,
      savedRegister,link,a,b,d,e,stack,Crypto.HMACSHA256.RISCV64.aligned_link _ c.alignedReturn]
  all_goals try exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.alignedReturn
  all_goals simp (config := {decide := true}) [CPU.reg,CPU.put,CPU.advance]

theorem return_run {base : Addr} (c : Invocation base) (s : CPU) (ctx : Context c.cpu s)
    (sp : s.reg 2#5 = (scratch c.cpu).base)
    (pc : s.pc = c.cpu.pc + 0xcc#64) :
    Path c.cpu s (observations restoreFrame s) (execute restoreFrame s) ∧ Returned c.cpu s (execute restoreFrame s) := by
  have windows : SizedWindows 624 [2] [] s := by
    refine ⟨?_, by simp⟩
    intro r member i aligned fits
    obtain rfl : r = 2#5 := by simpa using member
    rw [sp, spilled_offset]
    exact ctx.grants _ (c.readStack _ (by omega) (by change 3104 + i + 8 ≤ 3728; omega))
  have releases := frame_grants windows frame_checks.2.2.2.2.2.2.1
  have finishes : DataGrants (finish.map .core) (execute (release.map .core) s) :=
    frame_grants ⟨by simp, by simp⟩ frame_checks.2.2.2.2.2.2.2
  have data : DataGrants restoreFrame s := by
    have split : restoreFrame = release.map .core ++ finish.map .core := rfl
    rw [split, data_append]
    exact ⟨releases, finishes⟩
  have path := fragment_observations frame_checks.2.2.2.1 pc (ctx.placed c) data
  exact ⟨path, returned c ctx sp⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
