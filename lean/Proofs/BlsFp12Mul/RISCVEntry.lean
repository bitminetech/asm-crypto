import Proofs.BlsFp12Mul.RISCVLinked
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero reg_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core)
open Crypto.Poly1305.RISCV64 (scalar execute frameSlotAddress savedOffset reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords)

private theorem execute_cons (op : Crypto.Poly1305.RISCV64.Op) (tail : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    execute (op :: tail) s = execute tail (op.step s) := rfl

private theorem execute_nil (s : CPU) : execute [] s = s := rfl

private def spillSlot (localBytes : Nat) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance 4).write (s.mem.write64 (frameSlotAddress localBytes s slot) (s.reg slot.register))

private theorem spill_fold (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.store .double slot.register 2#5 (savedOffset localBytes slot)) 4)) s =
      slots.foldl (spillSlot localBytes) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => exact ih (spillSlot localBytes s slot)

private theorem spill_regs (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    (slots.foldl (spillSlot localBytes) s).regs = s.regs := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (tail.foldl (spillSlot localBytes) (spillSlot localBytes s slot)).regs = _
    rw [ih]
    rfl

private theorem spill_pc (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    (slots.foldl (spillSlot localBytes) s).pc = s.pc + BitVec.ofNat 64 (4 * slots.length) := by
  induction slots generalizing s with
  | nil => simp
  | cons slot tail ih =>
    rw [List.foldl_cons, ih]
    change s.pc + 4#64 + BitVec.ofNat 64 (4 * tail.length) = _
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm 4#64]

private theorem spill_memory (localBytes : Nat) (s : CPU) (n : Nat) (limit : n ≤ 13) :
    (((List.range n).map frameSlot).foldl (spillSlot localBytes) s).mem =
      writeWords s.mem (s.reg 2#5 + BitVec.ofNat 64 localBytes) (fun i => s.reg (frameSlot i).register) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    let mid := ((List.range n).map frameSlot).foldl (spillSlot localBytes) s
    change (spillSlot localBytes mid (frameSlot n)).mem = _
    have reg (r : Reg) : mid.reg r = s.reg r := by simp only [Crypto.RISCV64.CPU.reg, mid, spill_regs]
    simp only [spillSlot, Crypto.RISCV64.memory_write, frameSlotAddress, savedOffset,
      frameSlot_index ⟨n, by omega⟩, reg, mid, ih (by omega), writeWords, BitVec.ofNat_add, BitVec.add_assoc]

private theorem saved_base (s : CPU) (localBytes : Nat) :
    reservedStack s localBytes + BitVec.ofNat 64 localBytes = savedBase s := by
  rw [reservedStack, savedBase, Nat.add_comm, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]


def frameMemory (s : CPU) := writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

private def entryOps : List Crypto.Poly1305.RISCV64.Op :=
  scalar (.addi 2#5 2#5 (-1264#64)) 4 ::
    frameSlots.map (fun slot => scalar (.store .double slot.register 2#5 (savedOffset 1152 slot)) 4)

theorem entry_ops : enter = entryOps.map .core := rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem entered_effect (s : CPU) :
    let out := runDecoded enter s
    out.regs = (s.put 2#5 ((layout s).work)).regs ∧ out.pc = s.pc + 56#64 ∧ out.mem = frameMemory s := by
  let reserved := (s.advance 4).put 2#5 ((layout s).work)
  have entry : (scalar (.addi 2#5 2#5 (-1264#64)) 4).step s = reserved := by
    simp [reserved, layout, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg]
  have code : runDecoded enter s = frameSlots.foldl (spillSlot 1152) reserved := by
    rw [entry_ops, run_core, entryOps, execute_cons, entry, spill_fold]
  change (runDecoded enter s).regs = _ ∧ (runDecoded enter s).pc = _ ∧ (runDecoded enter s).mem = _
  rw [code, spill_regs, spill_pc]
  refine ⟨rfl, ?_, ?_⟩
  · change s.pc + 4#64 + 52#64 = _
    rw [BitVec.add_assoc]
    rfl
  · have table : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have sp : reserved.reg 2#5 = (layout s).work := by simp [reserved]
    have same (i : Nat) : reserved.reg (frameSlot i).register = s.reg (frameSlot i).register := by
      have atFrame (hi : i < 13) : reserved.reg (frameSlot i).register = s.reg (frameSlot i).register := by
        have checked : ∀ i : Fin 13, (frameSlot i.val).register ≠ 2#5 := by decide +kernel
        simp only [reserved, reg_put, if_neg (checked ⟨i, hi⟩), reg_advance]
        split
        · rename_i atZero
          rw [atZero, reg_zero]
        · rfl
      by_cases h : i < 13
      · exact atFrame h
      · have missing : frameSlots[i]? = none := List.getElem?_eq_none (by
          have size : frameSlots.length = 13 := by decide
          omega)
        change reserved.reg (frameSlots[i]?.getD ⟨i, 0⟩).register =
          s.reg (frameSlots[i]?.getD ⟨i, 0⟩).register
        rw [missing]
        exact (reg_zero _).trans (reg_zero _).symm
    rw [table, spill_memory _ _ _ (by decide), sp, funext same]
    unfold frameMemory
    change writeWords s.mem ((layout s).work + 1152#64) _ 13 = _
    have saved : (layout s).work + 1152#64 = savedBase s := saved_base s 1152
    rw [saved]

structure Pointers (initial curr : CPU) : Prop where
  result : curr.reg 9 = (layout initial).result
  left : curr.reg 18 = (layout initial).left
  right : curr.reg 19 = (layout initial).right
  work : curr.reg 2 = (layout initial).work

structure Captured (initial curr : CPU) : Prop where
  pointers : Pointers initial curr
  pc : curr.pc = initial.pc + 62#64
  memory : curr.mem = frameMemory initial

def captured (s : CPU) := runDecoded capture s

theorem capture_effect (s : CPU) : Captured s (captured s) := by
  obtain ⟨regs, pc, mem⟩ := entered_effect s
  have frameRegs (r : Reg) : (runDecoded enter s).reg r = (s.put 2#5 ((layout s).work)).reg r := by
    unfold CPU.reg; rw [regs]
  let q := runDecoded enter s
  have irq (r : Reg) (other : r ≠ 2#5) : q.reg r = s.reg r := by
    rw [frameRegs]
    simp only [reg_put, if_neg other]
    split
    · rename_i zero
      rw [zero, reg_zero]
    · rfl
  have sp : q.reg 2#5 = (layout s).work := by
    rw [frameRegs, reg_put, if_neg (by decide), if_pos rfl]
  rw [captured, capture, run_append]
  let set (x : CPU) (d r : Reg) := (x.advance 2).put d (x.reg r)
  have write (x : CPU) (d r : Reg) : (move d r).step x = set x d r := by
    simp [move, set, scalar, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    rw [show x.reg 0#5 = 0#64 from reg_zero x, BitVec.zero_add]
  have eval : runDecoded [move 9 10, move 18 11, move 19 12] q =
      (move 19 12).step ((move 18 11).step ((move 9 10).step q)) := by simp [runDecoded, List.foldl_cons]
  rw [eval, write, write, write]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, mem⟩ <;>
    simp (config := {decide := true}) [set, layout, irq 10#5 (by decide), irq 11#5 (by decide), irq 12#5 (by decide), sp, reg_put, reg_advance,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc]

  change (runDecoded enter s).pc + 6#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

end Crypto.BlsFp12Mul.RISCV64
