import Proofs.KzgShiftVals.RISCVCode
import Proofs.Poly1305.RISCV64Fragments

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64
open Crypto.Poly1305.RISCV64 (Op execute checkFragment)
open Crypto.X25519.Add.RISCV64 (scalar)

def tested (s : CPU) : CPU := execute testIndex s

theorem test_effect (s : CPU) :
    tested s = s.advance (if (s.reg 18#5).toNat ≤ (s.reg 20#5).toNat then 90 else 4) := by
  simp [tested, testIndex, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.advance, BitVec.ult]
  split <;> rfl

theorem test_pc {base : Addr} {s : CPU} {i n : Nat} (pc : s.pc = base + 0x44#64)
    (index : s.reg 20#5 = BitVec.ofNat 64 i) (count : s.reg 18#5 = BitVec.ofNat 64 n)
    (order : i ≤ n) (fits : n < 2 ^ 64) :
    (tested s).pc = base + if i = n then 0x9e#64 else 0x48#64 := by
  rw [test_effect, pc_advance, index, count, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (order.trans_lt fits), pc, BitVec.add_assoc]
  by_cases last : i = n
  · rw [if_pos (by omega : n ≤ i), if_pos last]
    rfl
  · rw [if_neg (by omega : ¬n ≤ i), if_neg last]
    rfl

def valueArguments (s : CPU) : CPU := execute valueOperands s

def powerArguments (s : CPU) : CPU := execute powerOperands s

private theorem value_effect (s : CPU) :
    valueArguments s =
      let dst := (s.reg 20#5 <<< 5) + s.reg 9#5
      (((s.put 10#5 dst).put 11#5 (s.reg 2#5)).put 12#5 (s.reg 2#5 + 32#64)).advance 10 := by
  simp (config := {decide := true}) [valueArguments, valueOperands, move, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    reg_zero, reg_advance, reg_put]
  simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc]

private theorem power_effect (s : CPU) :
    powerArguments s =
      (((s.put 10#5 (s.reg 2#5)).put 11#5 (s.reg 19#5)).put 12#5 (s.reg 2#5 + 32#64)).advance 6 := by
  simp (config := {decide := true}) [powerArguments, powerOperands, move, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    reg_advance, reg_put]
  simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc]
  rw [show s.reg 0#5 = 0#64 from reg_zero s, BitVec.zero_add]

structure Setup (s t : CPU) (destination left right : Addr) (width : Nat) : Prop where
  destination : t.reg 12#5 = destination
  left : t.reg 10#5 = left
  right : t.reg 11#5 = right
  pc : t.pc = s.pc + BitVec.ofNat 64 width
  memory : t.mem = s.mem
  saved : ∀ r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg), t.reg r = s.reg r

private theorem setup_fields (s : CPU) (a b c : Addr) (width : Nat) :
    Setup s ((((s.put 10#5 a).put 11#5 b).put 12#5 c).advance width) c a b width := by
  refine ⟨by simp, by simp, by simp, pc_advance _ _, rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp

theorem value_arguments (s : CPU) :
    let dst := (s.reg 20#5 <<< 5) + s.reg 9#5
    Setup s (valueArguments s) (s.reg 2#5 + 32#64) dst (s.reg 2#5) 10 := by
  dsimp only
  rw [value_effect]
  exact setup_fields _ _ _ _ _

theorem power_arguments (s : CPU) : Setup s (powerArguments s) (s.reg 2#5 + 32#64) (s.reg 2#5) (s.reg 19#5) 6 := by
  rw [power_effect]
  exact setup_fields _ _ _ _ _

def advanced (s : CPU) := execute nextIndex s

theorem advance_effect (s : CPU) :
    advanced s = {(s.put 20#5 (s.reg 20#5 + 1#64)) with pc := s.pc - 86#64} := by
  simp (config := {decide := true}) [advanced, nextIndex, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem fragments_checked :
    checkFragment riscvInstructions 0 (enter ++ locateOne) = true ∧
    checkFragment riscvInstructions 0x30 copyWord = true ∧
    checkFragment riscvInstructions 0x42 (startIndex ++ testIndex) = true ∧
    checkFragment riscvInstructions 0x48 (valueOperands ++ [nearCall riscvValueCall]) = true ∧
    checkFragment riscvInstructions 0x76 (powerOperands ++ [nearCall riscvPowerCall]) = true ∧
    checkFragment riscvInstructions 0x9a nextIndex = true ∧
    checkFragment riscvInstructions 0x9e ([scalar (.addi 10 0 0) 2] ++ shiftEpilogue) = true := by
  decide +kernel

end Crypto.Kzg.ShiftVals.RISCV64
