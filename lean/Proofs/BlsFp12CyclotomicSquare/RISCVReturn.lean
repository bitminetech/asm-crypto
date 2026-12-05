import Proofs.BlsFp12CyclotomicSquare.RISCVWrapperFrame

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_advance reg_put memory_advance memory_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core run_keeps_register)
open Crypto.Poly1305.RISCV64 (scalar callerLeave execute execute_append savedBase savedOffset
  frameSlotAddress caller_return_stack caller_return_slot caller_return_pc caller_return_memory)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 18000

def spillRegion (s : CPU) : Baseline.Region := ⟨lineSavedBase s, 112⟩

theorem spill_slice (s : CPU) : spillRegion s = slice (stack s) 1152 112 := by
  unfold spillRegion lineSavedBase slice stack
  congr 1
  bv_omega

theorem spill_valid {base : Addr} (c : Invocation base) : (spillRegion c.cpu).Valid := by
  rw [spill_slice]
  exact slice_valid _ 1152 112 c.stackValid (by change 1152 + 112 ≤ 1264; decide) (by decide)

theorem spill_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (spillRegion c.cpu).Contains p → (stack c.cpu).Contains p := by
  rw [spill_slice]
  exact slice_inside _ 1152 112 c.stackValid (by change 1152 + 112 ≤ 1264; decide) (by decide) p

theorem spill_child_apart {base : Addr} (c : Invocation base) :
    (spillRegion c.cpu).Disjoint (layout c.cpu).child := by
  rw [spill_slice, child_slice]
  exact fun p h => slices_disjoint _ 0 384 1152 112 c.stackValid (by decide)
    (by change 1152+112 ≤ 1264; decide) (by decide) (by decide) p h.symm

theorem spill_work_apart {base : Addr} (c : Invocation base) :
    (spillRegion c.cpu).Disjoint (layout c.cpu).workRegion := by
  rw [spill_slice, work_slice]
  exact fun p h => slices_disjoint _ 384 768 1152 112 c.stackValid (by decide)
    (by change 1152+112 ≤ 1264; decide) (by decide) (by decide) p h.symm

theorem capture_outside {base : Addr} (c : Invocation base) (p : Addr)
    (away : ¬ (spillRegion c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(capture_effect c.cpu).memory, frameMemory]
  exact writeWords_outside _ _ _ 13 _ (Nat.le_trans (by decide : 104 ≤ 112)
    (caller_outside_delta _ (spill_valid c) p away))

private def loadAt (width : Nat) (slot : FrameSlot) : Crypto.Poly1305.RISCV64.Op :=
  scalar (.load .double slot.register 2#5 (savedOffset 768 slot)) width

private theorem reload_retime (slots : List FrameSlot) (s t : CPU)
    (rg : s.regs = t.regs) (mem : s.mem = t.mem) :
    let wide := execute (slots.map (loadAt 4)) s
    let short := execute (slots.map (loadAt 2)) t
    wide.regs = short.regs ∧ wide.mem = short.mem := by
  induction slots generalizing s t with
  | nil => exact ⟨rg, mem⟩
  | cons slot rest ih =>
    change (execute (rest.map (loadAt 4)) ((loadAt 4 slot).step s)).regs = _ ∧ _
    have eqReg (r : Reg) : s.reg r = t.reg r := by simp only [CPU.reg, rg]
    have data : s.mem.read64 (s.reg 2#5 + savedOffset 768 slot) =
        t.mem.read64 (t.reg 2#5 + savedOffset 768 slot) := by rw [eqReg, mem]
    have stateEq (q : CPU) (width : Nat) :
        (loadAt width slot).step q = (q.advance width).put slot.register
          (q.mem.read64 (q.reg 2#5 + savedOffset 768 slot)) := rfl
    refine ih ((loadAt 4 slot).step s) ((loadAt 2 slot).step t) ?_ ?_
    · rw [stateEq s 4, stateEq t 2, data]
      simp only [CPU.put, CPU.advance, rg]
    · rw [stateEq s 4, stateEq t 2, memory_put, memory_put, memory_advance, memory_advance, mem]

private theorem finish_retime (s t : CPU) (rg : s.regs = t.regs) (mem : s.mem = t.mem) :
    let wide := execute [scalar (.addi 2 2 880) 4, scalar .ret 2] s
    let short := execute [scalar (.addi 2 2 880) 2, scalar .ret 2] t
    wide.regs = short.regs ∧ wide.mem = short.mem ∧ wide.pc = short.pc := by
  have reg (r : Reg) : s.reg r = t.reg r := by simp only [CPU.reg, rg]
  simp (config := {decide := true}) [execute, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.reg, rg, mem]

set_option maxRecDepth 17000 in
theorem leave_retime (s : CPU) :
    let wide := runDecoded leave s
    let short := execute (callerLeave 768) s
    wide.regs = short.regs ∧ wide.mem = short.mem ∧ wide.pc = short.pc := by
  have code : leave = ((frameSlots.map (loadAt 4)) ++
      [scalar (.addi 2 2 880) 4, scalar .ret 2]).map Op.core := rfl
  have other : callerLeave 768 = frameSlots.map (loadAt 2) ++
      [scalar (.addi 2 2 880) 2, scalar .ret 2] := rfl
  change (runDecoded leave s).regs = _ ∧ _
  rw [code, run_core, other, execute_append, execute_append]
  obtain ⟨rg, mem⟩ := reload_retime frameSlots s s rfl rfl
  exact finish_retime _ _ rg mem

structure Returned (start curr out : CPU) : Prop where
  memory : out.mem = curr.mem
  returns : out.pc = start.reg 1#5
  stack : out.reg 2#5 = start.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = start.reg (frameSlot i.val).register

set_option maxRecDepth 18000 in
theorem return_effect {base : Addr} (c : Invocation base) {s : CPU}
    (sp : s.reg 2#5 = (layout c.cpu).work)
    (held : ∀ p, (spillRegion c.cpu).Contains p → s.mem.cells p = (frameMemory c.cpu).cells p) :
    Returned c.cpu s (runDecoded leave s) := by
  obtain ⟨regs, mem, pc⟩ := leave_retime s
  have reg (r : Reg) :
      (runDecoded leave s).reg r = (execute (callerLeave 768) s).reg r := by simp only [CPU.reg, regs]
  have lineSavedBaseEq : s.reg 2#5 + 768#64 = lineSavedBase c.cpu := by
    rw [sp]
    change c.cpu.reg 2#5 - 880#64 + 768#64 = c.cpu.reg 2#5 - 112#64
    bv_omega
  have saved (i : Fin 13) :
      s.mem.read64 (lineSavedBase c.cpu + BitVec.ofNat 64 (8 * Fin.val i)) =
        c.cpu.reg (frameSlot i.val).register := by
    have word :
        (frameMemory c.cpu).read64 (lineSavedBase c.cpu + BitVec.ofNat 64 (8 * Fin.val i)) =
          c.cpu.reg (frameSlot i.val).register := by
      unfold frameMemory
      exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)
    refine (read64_eq_of_cells _ ?_).trans word
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset _ (spill_valid c) (8 * i.val + (j : Fin 8).val) (by change _ < 112; omega))
  refine ⟨mem.trans (caller_return_memory 768 s), ?_, ?_, ?_⟩
  · rw [pc, caller_return_pc, lineSavedBaseEq]
    have saved0 : s.mem.read64 (lineSavedBase c.cpu) = c.cpu.reg 1#5 := by simpa using saved 0
    rw [saved0]
    exact aligned_link _ c.alignedReturn
  · rw [reg, caller_return_stack, sp]
    change c.cpu.reg 2#5 - 880#64 + 880#64 = _
    bv_omega
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      have all : ∀ k : Fin 13, frameSlot k.val ∈ frameSlots := by decide +kernel
      exact all i
    rw [reg, caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, lineSavedBaseEq]
    exact saved i

end Crypto.BlsFp12CyclotomicSquare.RISCV64
