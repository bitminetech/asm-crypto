import Proofs.KzgFrMul.RISCVRounds
import Proofs.KzgFrMul.RISCVExit

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)

def saveRegs : List Reg := [8, 9, 18, 19, 20, 21, 22, 23, 24]
def savedStack (s : CPU) : Addr := s.reg 2 - 80#64

def saveInstruction (slot : Reg × Nat) : Op :=
  scalar (.store .double slot.1 2 (BitVec.ofNat 64 (8 * slot.2))) 2

def allocate : Op := scalar (.addi 2 2 (-80)) 2

def stackSaves : List Op := allocate :: saveRegs.zipIdx.map saveInstruction

def saveAt (slots : List (Reg × Nat)) (s : CPU) : Memory := slots.foldl (fun m (r,i) =>
  m.write64 (s.reg 2 + BitVec.ofNat 64 (8 * i)) (s.reg r)) s.mem

def savedMemory (s : CPU) : Memory := (saveRegs.zipIdx).foldl (fun m (r,i) =>
  m.write64 (savedStack s + BitVec.ofNat 64 (8 * i)) (s.reg r)) s.mem

def loadInputs : List Op := entry.drop 10

private theorem entry_shape : entry = stackSaves ++ loadInputs := by decide +kernel

private theorem execute_append (first rest : List Op) (s : CPU) : execute (first ++ rest) s = execute rest (execute first s) := by
  simp only [execute, List.foldl_append]

private theorem save_one (s : CPU) (slot : Reg × Nat) : (saveInstruction slot).step s =
    (s.write (s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (8 * slot.2)) (s.reg slot.1))).advance 2 := rfl

private theorem saves_model (s : CPU) (slots : List (Reg × Nat)) :
    let out := execute (slots.map saveInstruction) s
    out.mem = saveAt slots s ∧ out.pc = s.pc + BitVec.ofNat 64 (2 * slots.length) ∧ out.regs = s.regs := by
  induction slots generalizing s with
  | nil =>
    simp [execute, saveAt]
  | cons slot tail ih =>
    let mid := (s.write (s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (8 * slot.2)) (s.reg slot.1))).advance 2
    have step : execute (List.map saveInstruction (slot :: tail)) s = execute (tail.map saveInstruction) mid := by
      simp only [List.map_cons, execute, List.foldl_cons, save_one, mid]
    obtain ⟨mem, pc, regs⟩ := ih mid
    have remaining : saveAt tail mid = saveAt (slot :: tail) s := by
      simp only [saveAt, List.foldl_cons, mid, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance,
        Crypto.RISCV64.memory_write, Crypto.RISCV64.memory_advance]
    have nextPc : mid.pc = s.pc + 2#64 := rfl
    change (execute (List.map saveInstruction (slot :: tail)) s).mem = _ ∧
      (execute (List.map saveInstruction (slot :: tail)) s).pc = _ ∧
      (execute (List.map saveInstruction (slot :: tail)) s).regs = _
    rw [step]
    refine ⟨mem.trans remaining, ?_, regs⟩
    rw [pc, nextPc, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_cons, Nat.mul_add, Nat.mul_one]
    rw [Nat.add_comm 2]

private def allocated (s : CPU) : CPU := (s.put 2#5 (savedStack s)).advance 2

theorem allocate_effect (s : CPU) : allocate.step s = allocated s := by
  simp [allocate, allocated, savedStack, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg] <;> rfl

private theorem fold_saved (start : Addr) (before after : Reg → Addr) (slots : List (Reg × Nat))
    (values : ∀ slot ∈ slots, after slot.1 = before slot.1) (memory : Memory) :
    slots.foldl (fun m (r,i) => m.write64 (start + BitVec.ofNat 64 (8 * i)) (after r)) memory =
      slots.foldl (fun m (r,i) => m.write64 (start + BitVec.ofNat 64 (8 * i)) (before r)) memory := by
  induction slots generalizing memory with
  | nil => simp only [List.foldl_nil]
  | cons slot tail ih =>
    simp only [List.foldl_cons, values slot List.mem_cons_self]
    exact ih (fun p found => values p (List.mem_cons_of_mem _ found)) _

set_option maxRecDepth 12000 in
theorem stack_effect (s : CPU) :
    let after := execute stackSaves s
    after.mem = savedMemory s ∧ after.pc = s.pc + 20#64 ∧ after.reg 2#5 = savedStack s ∧
      ∀ r : Reg, r ≠ 2#5 → after.reg r = s.reg r := by
  let after := execute (saveRegs.zipIdx.map saveInstruction) (allocated s)
  have first : execute stackSaves s = after := by
    simp only [stackSaves, execute, List.foldl_cons, allocate_effect, after]
  obtain ⟨mem, pc, regs⟩ := saves_model (allocated s) saveRegs.zipIdx
  have kept (r : Reg) (h : r ≠ 2#5) : (allocated s).reg r = s.reg r := by
    rw [allocated, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_neg h]
    by_cases zero : r = (0 : Reg)
    · subst r
      rw [if_pos rfl]
      exact (Crypto.RISCV64.reg_zero s).symm
    · rw [if_neg zero]
  have stack : (allocated s).reg (2 : Reg) = savedStack s := by
    change (allocated s).reg 2#5 = savedStack s
    simp [allocated]
  have values : ∀ slot ∈ saveRegs.zipIdx, (allocated s).reg slot.1 = s.reg slot.1 := by
    intro slot atSlot
    apply kept
    have allowed : ∀ p ∈ saveRegs.zipIdx, p.1 ≠ 2#5 := by decide +kernel
    exact allowed slot atSlot
  have memory : saveAt (saveRegs.zipIdx) (allocated s) = savedMemory s := by
    unfold saveAt savedMemory
    rw [show (allocated s).mem = s.mem from rfl, stack]
    exact fold_saved (savedStack s) s.reg (allocated s).reg saveRegs.zipIdx values s.mem
  have sameReg (r : Reg) : after.reg r = (allocated s).reg r := by
    unfold CPU.reg
    rw [show after.regs = (allocated s).regs from regs]
  have timing : after.pc = s.pc + 20#64 := by
    exact pc.trans (show (allocated s).pc + BitVec.ofNat 64 (2 * saveRegs.zipIdx.length) = _ by
      simp only [allocated, Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc]
      rfl)
  change (execute stackSaves s).mem = _ ∧ (execute stackSaves s).pc = _ ∧ (execute stackSaves s).reg 2#5 = _ ∧ _
  rw [first]
  exact ⟨mem.trans memory, timing, (sameReg _).trans stack, fun r excluded => (sameReg r).trans (kept r excluded)⟩

def loadWords (m : Memory) (p : Addr) : List Addr :=
  [m.read64 p, m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64)]

structure LoadedInputs (s out : CPU) : Prop where
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 28#64
  output : out.reg 10 = s.reg 10
  right : out.reg 12 = s.reg 12
  link : out.reg 1 = s.reg 1
  stack : out.reg 2 = s.reg 2
  table : out.reg 23 = s.pc + 19412#64
  left : inputWords out = loadWords s.mem (s.reg 11)
  clear : pack (shiftedWords out) = 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem load_effect (s : CPU) : LoadedInputs s (execute loadInputs s) := by
  constructor <;>
    simp (config := {decide := true}) [loadInputs, entry, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, inputWords, loadWords,
      shiftedWords, accumulatorWords, pack] <;>
    bv_kernel

structure EntryFrame (s out : CPU) : Prop where
  memory : out.mem = savedMemory s
  pc : out.pc = s.pc + 48#64
  output : out.reg 10 = s.reg 10
  right : out.reg 12 = s.reg 12
  link : out.reg 1 = s.reg 1
  stack : out.reg 2 = savedStack s
  table : out.reg 23 = s.pc + BitVec.ofNat 64 riscvModulusOffset
  left : inputWords out = loadWords (savedMemory s) (s.reg 11)
  clear : pack (shiftedWords out) = 0

theorem entry_effect (s : CPU) : EntryFrame s (execute entry s) := by
  let saved := execute stackSaves s
  obtain ⟨memory, pc, stack, kept⟩ := stack_effect s
  have loaded := load_effect saved
  rw [entry_shape, execute_append]
  refine ⟨loaded.memory.trans memory, ?_, loaded.output.trans (kept 10 (by decide)),
    loaded.right.trans (kept 12 (by decide)), loaded.link.trans (kept 1 (by decide)),
    loaded.stack.trans stack, ?_, ?_, loaded.clear⟩
  · rw [loaded.pc, pc, BitVec.add_assoc]
    rfl
  · rw [loaded.table, pc, BitVec.add_assoc]
    rfl
  · rw [loaded.left, memory, kept 11 (by decide)]

end Crypto.Kzg.FrMul.RISCV64
