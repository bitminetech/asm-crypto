import Proofs.BlsFinalExponentiation.RISCVGuard

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded run_core run_append
  linear_run_pc run_keeps_register observations_length)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase caller_return_pc caller_return_stack caller_return_memory
  caller_return_slot frameSlotAddress savedOffset caller_enter_saved)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlots aligned_link)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants sized_phase_public)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

def restored (s : CPU) := runDecoded leave s
def exitTrace (s : CPU) := trace reload s ++ trace finish (runDecoded reload s)

variable {base : Addr} {s t : CPU} {events : List (List Observation)}

structure AtRestore (c : Invocation base) (s : CPU) (events : List (List Observation)) : Prop where
  path : Path c.start c.ambient c.cpu events s
  pc : s.pc = c.start.pc + 310#64
  sp : s.reg 2#5 = savedBase c.cpu
  platform : Platform c.cpu s
  savedCells : ∀ p, (saves c.cpu).Contains p → s.mem.cells p = (saved c.cpu).mem.cells p
  result : Outcome (buffers c.cpu c.size) c.cpu.mem s.mem (s.reg 10#5)
  frame : ∀ p, ¬c.scope.exclusive p → s.mem.cells p = c.cpu.mem.cells p

structure NativeResult (c : Invocation base) (t : CPU) : Prop where
  result : Outcome (buffers c.cpu c.size) c.cpu.mem t.mem (t.reg 10#5)
  pc : t.pc = c.cpu.reg 1#5
  sp : t.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : Platform c.cpu t
  frame : ∀ p, ¬c.scope.exclusive p → t.mem.cells p = c.cpu.mem.cells p

variable {c : Invocation base}

theorem AtRestore.savedWord (h : AtRestore c s events) (i : Fin 13) :
    s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (frameSlot i.val).register := by
  have same : s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      (saved c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply h.savedCells
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.saveValid _ (by change _ < 112; omega)
  rw [same,saved,prologue,run_core]
  exact caller_enter_saved c.cpu 0 i

theorem AtRestore.replay (h : AtRestore c s events) :
    Path c.start c.ambient s (exitTrace s) (restored s) := by
  have m : Placed c.start s.mem :=
    c.entry.placed.keep (fun p hit => h.frame p (fun w => (c.entry.separated p w).2 hit)) h.path.permissions
  have read : SizedWindows 112 [2] [] s := by
    refine ⟨?_,by simp⟩
    intro r hr off aligned fit
    have only : r = 2#5 := by simpa using hr
    subst r
    rw [h.sp]
    exact read_window (s := s) c.saveValid
      (fun p hit => h.path.read p (c.entry.readExclusive p (.inl (c.save_inside p hit))))
      c.saveAligned off aligned fit
  have first := m.part (a := c.ambient) wrapper_checks.2.2.2.2.1 h.pc
    (sized_phase_grants read wrapper_windows.2.2.2.2.2.2.1)
  have pc : (runDecoded reload s).pc = c.start.pc + 336#64 := by
    rw [linear_run_pc reload s (by decide +kernel),h.pc,BitVec.add_assoc]; rfl
  have core : (runDecoded leave s).mem = s.mem := by rw [leave,run_core,caller_return_memory]
  have lastMem (u : CPU) : (runDecoded finish u).mem = u.mem := rfl
  rw [show leave = reload ++ finish by decide +kernel,run_append,lastMem] at core
  have after : Placed c.start (runDecoded reload s).mem := by rw [core]; exact m
  have last := after.part (a := c.ambient) wrapper_checks.2.2.2.2.2 pc
    (no_windows wrapper_windows.2.2.2.2.2.2.2)
  rw [restored,show leave = reload ++ finish by decide +kernel,run_append]
  exact first.append last

theorem return_keep (s : CPU) (r : Reg) (hr : r = 3#5 ∨ r = 4#5 ∨ r = 10#5) :
    (restored s).reg r = s.reg r := by
  apply run_keeps_register
  have checked : leave.all (fun op => op.registerTarget.all (· != r)) = true := by
    rcases hr with rfl|rfl|rfl <;> decide +kernel
  intro op member target
  have ok := List.all_eq_true.mp checked op member
  rw [target] at ok
  simp at ok

theorem AtRestore.done (h : AtRestore c s events) : NativeResult c (restored s) := by
  have ep : restored s = Crypto.Poly1305.RISCV64.execute (callerLeave 0) s := run_core _ _
  have mem : (restored s).mem = s.mem := by rw [ep,caller_return_memory]
  constructor
  · rw [mem,return_keep _ _ (by decide)]; exact h.result
  · rw [ep,caller_return_pc,h.sp,BitVec.add_zero]
    have link := h.savedWord 0
    change s.mem.read64 (savedBase c.cpu + 0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact aligned_link _ c.entry.returnAligned
  · rw [ep,caller_return_stack,h.sp]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,rfl⟩
    rw [ep,caller_return_slot _ _ _ member,frameSlotAddress,savedOffset,h.sp,frameSlot_index i]
    simpa only [Nat.zero_add] using h.savedWord i
  · intro r hr
    exact (return_keep s r (hr.imp_right Or.inl)).trans (h.platform r hr)
  · rw [mem]; exact h.frame

theorem exit_public (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) : exitTrace s = exitTrace t := by
  have a := sized_phase_public wrapper_windows.2.2.2.2.2.2.1 public_checks.2.2.2.2.2.2.1 pc (by
    intro r h
    change r ∈ ([2] : List Reg) at h
    have only : r = 2#5 := by simpa using h
    subst r
    exact sp)
  have b := sized_phase_public (s := runDecoded reload s) (t := runDecoded reload t)
    wrapper_windows.2.2.2.2.2.2.2 public_checks.2.2.2.2.2.2.2
    (by rw [linear_run_pc reload s (by decide +kernel),linear_run_pc reload t (by decide +kernel),pc])
    (by intro r h; cases h)
  simp only [exitTrace,trace,a,b]

end Crypto.BlsFinalExponentiation.RISCV64
