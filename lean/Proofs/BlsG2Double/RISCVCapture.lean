import Proofs.BlsG2Double.RISCVResources
import Proofs.BlsG2Double.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Double.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance reg_write pc_put pc_advance
  memory_put memory_advance memory_write)
open Crypto.Poly1305.RISCV64 (execute execute_append callerEnter caller_enter_execution savedOffset)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)

private theorem store_effect (s : CPU) (r : Reg) (off : Addr) :
    (scalar (.store .double r 2 off) 2).step s =
      (s.advance 2).write (s.mem.write64 (s.reg 2 + off) (s.reg r)) := rfl

theorem enter_effect (s : CPU) :
    let t := execute enter s
    t.regs = (s.put 2 (layout s).work).regs ∧
    t.mem = writeWords s.mem (s.reg 2 - 32#64) (fun i => s.reg (compactSaved i)) 3 ∧
    t.pc = s.pc + 8#64 := by
  let start := (s.advance 2).put 2 (s.reg 2 + (-416#64))
  let first := (start.advance 2).write (start.mem.write64 (start.reg 2 + 384#64) (start.reg 1))
  let second := (first.advance 2).write (first.mem.write64 (first.reg 2 + 392#64) (first.reg 9))
  let third := (second.advance 2).write (second.mem.write64 (second.reg 2 + 400#64) (second.reg 18))
  have steps : execute enter s = third := by
    simp only [enter, execute, List.foldl_cons, List.foldl_nil, store_effect]
    rfl
  rw [steps]
  have startWork : s.reg 2 + (-416#64) = (layout s).work := by
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have startRegs : start.regs = (s.put 2 (layout s).work).regs := by
    simp only [start, startWork, CPU.put, CPU.advance]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [third, second, first, CPU.write, CPU.advance] using startRegs
  · simp only [third, second, first, memory_write, reg_write, reg_advance, memory_advance]
    have initialMemory : start.mem = s.mem := by simp only [start, memory_put, memory_advance]
    rw [initialMemory]
    have sp : start.reg 2 = s.reg 2 + (-416#64) := by
      simp (config := {decide := true}) only [start, reg_put, if_true, if_false]
    have ra : start.reg 1 = s.reg 1 := by
      simp (config := {decide := true}) only [start, reg_put, reg_advance, if_true, if_false]
    have s1 : start.reg 9 = s.reg 9 := by
      simp (config := {decide := true}) only [start, reg_put, reg_advance, if_true, if_false]
    have s2 : start.reg 18 = s.reg 18 := by
      simp (config := {decide := true}) only [start, reg_put, reg_advance, if_true, if_false]
    have at0 : start.reg 2 + 384#64 = s.reg 2 - 32#64 + 0#64 := by rw [sp]; bv_omega
    have at1 : start.reg 2 + 392#64 = s.reg 2 - 32#64 + 8#64 := by rw [sp]; bv_omega
    have at2 : start.reg 2 + 400#64 = s.reg 2 - 32#64 + 16#64 := by rw [sp]; bv_omega
    rw [at0,at1,at2,ra,s1,s2]
    rfl
  · simp only [third, second, first, start, CPU.write, pc_put, pc_advance]
    bv_omega

structure Captured (s t : CPU) : Prop where
  src : t.reg 18 = (layout s).source
  dst : t.reg 9 = (layout s).destination
  stack : t.reg 2 = (layout s).work
  memory : t.mem = writeWords s.mem (s.reg 2-32#64) (fun i => s.reg (compactSaved i)) 3
  pc : t.pc = s.pc+12#64

theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  obtain ⟨regs,mem,pc⟩ := enter_effect s
  have known (reg : Reg) : (execute enter s).reg reg = (s.put 2 (layout s).work).reg reg := by
    unfold CPU.reg
    rw [regs]
  rw [capture, execute_append]
  generalize save : execute enter s = t
  rw [save] at mem pc known
  constructor <;>
    simp [layout, execute, scalar_add,
      reg_zero, reg_put, reg_advance, pc_put, pc_advance, mem, pc, known, BitVec.add_assoc]

end Crypto.BlsG2Double.RISCV64
