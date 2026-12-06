import Proofs.BlsG1Add.RISCVCode
import Proofs.BlsG1Add.RISCVDecode
import Proofs.BlsG1Add.Select

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_put pc_advance memory_advance)
open Crypto.Poly1305.RISCV64 (Op scalar execute execute_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def blend (dst temp alternative flag : Reg) : List Op :=
  [scalar (.xor temp alternative dst) 4, scalar (.and temp temp flag) 4, scalar (.xor dst dst temp) 4]

def selectionWord : List Op :=
  [scalar (.load .double 5 29 576#64) 4, scalar (.load .double 6 29 288#64) 4,
   scalar (.load .double 28 29 0#64) 4] ++
  blend 28 6 6 14 ++ blend 5 28 28 15 ++
  [scalar (.load .double 6 10 0#64) 4] ++ blend 5 6 6 16 ++
  [scalar (.load .double 6 11 0#64) 4] ++ blend 5 6 6 17 ++
  [scalar (.store .double 5 12 0#64) 4]

def advance : List Op :=
  [scalar (.addi 29 29 8#64) 2, scalar (.addi 10 10 8#64) 2,
   scalar (.addi 11 11 8#64) 2, scalar (.addi 12 12 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-82#64)) 4]

def iterationCode := selectionWord ++ advance

theorem exact_iteration :
    checkFragment riscvSelectInstructions 208 (iterationCode.map .core) = true := by decide +kernel

def choose (x y flag : Addr) : Addr := x ^^^ ((x ^^^ y) &&& flag)

def selectedWord (s : CPU) : Addr :=
  let infinity := s.mem.read64 (s.reg 29)
  let doubled := s.mem.read64 (s.reg 29 + 288#64)
  let generic := s.mem.read64 (s.reg 29 + 576#64)
  let exceptional := choose infinity doubled (s.reg 14)
  let finite := choose generic exceptional (s.reg 15)
  let secondChecked := choose finite (s.mem.read64 (s.reg 10)) (s.reg 16)
  choose secondChecked (s.mem.read64 (s.reg 11)) (s.reg 17)

structure WordEffect (s t : CPU) : Prop where
  mem : t.mem = s.mem.write64 (s.reg 12) (selectedWord s)
  registers : ∀ reg : Reg, reg ≠ 5#5 → reg ≠ 6#5 → reg ≠ 28#5 → t.reg reg = s.reg reg
  pc : t.pc = s.pc+72#64

theorem word_effect (s : CPU) : WordEffect s (execute selectionWord s) := by
  have mem : (execute selectionWord s).mem = s.mem.write64 (s.reg 12) (selectedWord s) := by
    simp [selectionWord, blend, selectedWord, choose, scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, reg_put, reg_advance, pc_advance,
      pc_put, BitVec.xor_comm, BitVec.add_assoc]
  refine ⟨mem, ?_, ?_⟩
  · intro reg r5 r6 r28
    by_cases rz : reg = 0#5 <;>
      simp [rz, reg_zero, selectionWord, blend, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store, reg_put, reg_advance, pc_advance, pc_put, r5, r6, r28] <;> exact (reg_zero s).symm
  · simp [selectionWord, blend, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store, reg_put, reg_advance, pc_advance, pc_put, BitVec.add_assoc]

theorem select_with_masks (s : CPU) (fi si u v : Bool)
    (f : s.reg 17 = mask fi) (q : s.reg 16 = mask si) (x : s.reg 15 = mask u) (y : s.reg 14 = mask v) :
    selectedWord s = select fi si u v (s.mem.read64 (s.reg 10)) (s.mem.read64 (s.reg 11))
      (s.mem.read64 (s.reg 29 + 576#64)) (s.mem.read64 (s.reg 29 + 288#64))
      (s.mem.read64 (s.reg 29)) := by
  simp only [selectedWord, choose, f, q, x, y, mask_select, select]


structure CursorEffect (s t : CPU) : Prop where
  mem : t.mem = s.mem
  first : t.reg 10#5 = s.reg 10#5+8#64
  second : t.reg 11#5 = s.reg 11#5+8#64
  dst : t.reg 12#5 = s.reg 12#5+8#64
  work : t.reg 29#5 = s.reg 29#5+8#64
  count : t.reg 7#5 = s.reg 7#5-1#64
  masks : ∀ r : Fin 4, t.reg (14#5 + BitVec.ofNat 5 r.val) = s.reg (14#5 + BitVec.ofNat 5 r.val)
  pc : t.pc = if s.reg 7#5 = 1#64 then s.pc+14#64 else s.pc-72#64

theorem cursor_effect (s : CPU) : CursorEffect s (execute advance s) := by
  have one (w : Addr) : (w + 18446744073709551615#64) = 0#64 ↔ w = 1#64 := by
    change (w + (-1#64 : Addr)) = 0#64 ↔ w = 1#64
    rw [← BitVec.sub_eq_add_neg]
    bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro r
  all_goals try fin_cases r
  all_goals
    by_cases done : s.reg 7#5 = 1#64 <;>
      simp [done, advance, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
      reg_put, reg_advance, pc_put, pc_advance, reg_zero, show s.reg 0#5 = 0#64 from reg_zero s,
      one, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;>
    simp [CPU.reg, CPU.put, CPU.advance]

structure SelectIteration (s t : CPU) : Prop where
  mem : t.mem = s.mem.write64 (s.reg 12#5) (selectedWord s)
  first : t.reg 10#5 = s.reg 10#5+8#64
  second : t.reg 11#5 = s.reg 11#5+8#64
  dst : t.reg 12#5 = s.reg 12#5+8#64
  work : t.reg 29#5 = s.reg 29#5+8#64
  count : t.reg 7#5 = s.reg 7#5-1#64
  masks : ∀ r : Fin 4, t.reg (14#5 + BitVec.ofNat 5 r.val) = s.reg (14#5 + BitVec.ofNat 5 r.val)
  pc : t.pc = if s.reg 7#5 = 1#64 then s.pc+86#64 else s.pc

theorem iteration_effect (s : CPU) : SelectIteration s (execute iterationCode s) := by
  let u := execute selectionWord s
  have write : WordEffect s u := word_effect s
  have next : CursorEffect u (execute advance u) := cursor_effect u
  rw [iterationCode, execute_append]
  refine ⟨next.mem.trans write.mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [next.first, write.registers 10#5 (by decide) (by decide) (by decide)]
  · rw [next.second, write.registers 11#5 (by decide) (by decide) (by decide)]
  · rw [next.dst, write.registers 12#5 (by decide) (by decide) (by decide)]
  · rw [next.work, write.registers 29#5 (by decide) (by decide) (by decide)]
  · rw [next.count, write.registers 7#5 (by decide) (by decide) (by decide)]
  · intro r
    rw [next.masks]
    fin_cases r <;> exact write.registers _ (by decide) (by decide) (by decide)
  · rw [next.pc, write.pc, write.registers 7#5 (by decide) (by decide) (by decide)]
    simp [BitVec.add_assoc, BitVec.add_sub_cancel]

end Crypto.BlsG1Add.RISCV64
