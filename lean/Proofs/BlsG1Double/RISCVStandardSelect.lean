import Proofs.BlsG1Double.RISCVStandardDecode

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 11000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_put pc_advance memory_advance)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)

def makeMask : List Op := [.sltu 5 0 5, .core (.core (.sub 5 0 5))]
def mask (reduced : Addr) : Addr := if reduced = 0#64 then 0#64 else -1#64

theorem make_mask (s : CPU) : (execute makeMask s).reg 5#5 = mask (s.reg 5#5) := by
  by_cases noZ : s.reg 5#5 = 0#64
  · simp [makeMask, mask, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, reg_put, reg_advance, reg_zero, noZ]
  · have positive : 0 < (s.reg 5#5).toNat := Nat.pos_of_ne_zero (fun zero => noZ (BitVec.eq_of_toNat_eq zero))
    simp [makeMask, mask, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, reg_put, reg_advance, reg_zero, show s.reg 0#5 = 0#64 from reg_zero s, noZ, positive]

theorem xor_selection (original computed reduced : Addr) :
    original ^^^ ((computed ^^^ original) &&& mask reduced) =
      (if reduced = 0#64 then original else computed) := by
  by_cases zero : reduced = 0#64
  · simp [mask, zero]
  · rw [mask, if_neg zero, if_neg zero]
    have ones : (-1#64 : Addr) = BitVec.allOnes 64 := by decide
    rw [ones, BitVec.and_allOnes, BitVec.xor_comm computed original, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def merge : List Op := selectCycle.take 6

structure MergeResult (s t : CPU) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5) ^^^
    ((s.mem.read64 (s.reg 31#5) ^^^ s.mem.read64 (s.reg 29#5)) &&& s.reg 5#5))
  original : t.reg 29#5 = s.reg 29#5
  computed : t.reg 31#5 = s.reg 31#5
  destination : t.reg 30#5 = s.reg 30#5
  remaining : t.reg 7#5 = s.reg 7#5
  mask : t.reg 5#5 = s.reg 5#5
  pc : t.pc = s.pc + 24#64

theorem merge_effect (s : CPU) : MergeResult s (execute merge s) := by
  constructor <;>
    simp [merge, selectCycle, scalar, Crypto.Poly1305.RISCV64.scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store, reg_put, reg_advance, pc_advance, pc_put, BitVec.add_assoc]

structure TestStep (s t : CPU) : Prop where
  memory : t.mem = s.mem
  accumulator : t.reg 5#5 = (s.reg 5#5 ||| s.mem.read64 (s.reg 29#5))
  cursor : t.reg 29#5 = s.reg 29#5 + 8#64
  count : t.reg 7#5 = s.reg 7#5 - 1#64
  pc : t.pc = if s.reg 7#5 = 1#64 then s.pc+16#64 else s.pc

theorem test_cycle (s : CPU) : TestStep s (execute testCycle s) := by
  have test (w : Addr) : (w + 18446744073709551615#64) = 0#64 ↔ w = 1#64 := by
    change (w + (-1#64 : Addr)) = 0#64 ↔ w = 1#64
    rw [← BitVec.sub_eq_add_neg]
    bv_omega
  by_cases one : s.reg 7#5 = 1#64 <;> constructor <;>
    simp [one, testCycle, scalar, Crypto.Poly1305.RISCV64.scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
      Crypto.RISCV64.Width.load, reg_put, reg_advance, pc_put, pc_advance, BitVec.add_assoc, reg_zero,
      show s.reg 0#5 = 0#64 from reg_zero s, test, BitVec.sub_eq_add_neg] <;>
    simp [CPU.reg, CPU.put, CPU.advance]

def selectAdvance : List Op := selectCycle.drop 6

theorem select_split : selectCycle = merge ++ selectAdvance := rfl

structure SelectStep (s t : CPU) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5) ^^^
    ((s.mem.read64 (s.reg 31#5) ^^^ s.mem.read64 (s.reg 29#5)) &&& s.reg 5#5))
  original : t.reg 29#5 = s.reg 29#5 + 8#64
  computed : t.reg 31#5 = s.reg 31#5 + 8#64
  destination : t.reg 30#5 = s.reg 30#5 + 8#64
  count : t.reg 7#5 = s.reg 7#5 - 1#64
  mask : t.reg 5#5 = s.reg 5#5
  pc : t.pc = if s.reg 7#5 = 1#64 then s.pc+36#64 else s.pc

theorem select_cycle (s : CPU) : SelectStep s (execute selectCycle s) := by
  have test (w : Addr) : (w + 18446744073709551615#64) = 0#64 ↔ w = 1#64 := by
    change (w + (-1#64 : Addr)) = 0#64 ↔ w = 1#64
    rw [← BitVec.sub_eq_add_neg]
    bv_omega
  have moved (t : CPU) :
      let q := execute selectAdvance t
      q.mem = t.mem ∧ q.reg 29#5 = t.reg 29#5+8#64 ∧ q.reg 31#5 = t.reg 31#5+8#64 ∧
      q.reg 30#5 = t.reg 30#5+8#64 ∧ q.reg 7#5 = t.reg 7#5-1#64 ∧ q.reg 5#5 = t.reg 5#5 ∧
      q.pc = if t.reg 7#5 = 1#64 then t.pc+12#64 else t.pc-24#64 := by
    by_cases one : t.reg 7#5 = 1#64 <;>
      simp [one, selectAdvance, selectCycle, scalar, Crypto.Poly1305.RISCV64.scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, reg_put, reg_advance, pc_put, pc_advance, reg_zero,
      show t.reg 0#5 = 0#64 from reg_zero t, test, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;>
      simp [CPU.reg, CPU.put, CPU.advance]
  rw [select_split, execute_append]
  have first := merge_effect s
  obtain ⟨mem, old, new, dst, count, bitmask, pc⟩ := moved (execute merge s)
  refine ⟨mem.trans first.memory, ?_, ?_, ?_, ?_, bitmask.trans first.mask, ?_⟩
  · rw [old, first.original]
  · rw [new, first.computed]
  · rw [dst, first.destination]
  · rw [count, first.remaining]
  · rw [pc, first.pc, first.remaining]
    simp only [BitVec.add_assoc, BitVec.add_sub_cancel, show 24#64+12#64 = 36#64 from rfl]

end Crypto.BlsG1Double.Standard.RISCV64
