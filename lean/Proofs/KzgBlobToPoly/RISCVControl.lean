import Proofs.KzgBlobToPoly.RISCVInvocation
import Proofs.HMACSHA256.RISCV64Frame

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction Branch reg_advance reg_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.HMACSHA256.RISCV64 (HmacRoutine enterCode returnCode runOps runRange
  entered_decoded enteredFrame enter_frame returned_decoded restoredFrame return_frame)

def tested (s : CPU) : CPU := execute testIndex s

theorem test_effect (s : CPU) :
    tested s = s.advance (if (s.reg 9#5).toNat ≤ (s.reg 20#5).toNat then 24 else 4) := by
  simp [tested, testIndex, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.advance, BitVec.ult]
  split <;> rfl

theorem test_pc {base : Addr} {s : CPU} {i n : Nat} (pc : s.pc = base + 0x24#64)
    (index : s.reg 20#5 = BitVec.ofNat 64 i) (count : s.reg 9#5 = BitVec.ofNat 64 n)
    (order : i ≤ n) (fits : n < 2 ^ 64) :
    (tested s).pc = base + if i = n then 0x3c#64 else 0x28#64 := by
  rw [test_effect, pc_advance, index, count, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (order.trans_lt fits), pc, BitVec.add_assoc]
  by_cases last : i = n
  · rw [if_pos (by omega : n ≤ i), if_pos last]
    rfl
  · rw [if_neg (by omega : ¬n ≤ i), if_neg last]
    rfl

def arguments (s : CPU) : CPU := execute operands s

theorem args_effect (s : CPU) :
    arguments s =
      let offset := s.reg 20#5 <<< 5
      ((s.put 10#5 (s.reg 18#5 + offset)).put 11#5 (offset + s.reg 19#5)).advance 10 := by
  simp (config := {decide := true}) [arguments, operands, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    reg_advance, reg_put]
  simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc, Vector.set_comm]

def next (s : CPU) : CPU := execute increment s

theorem next_effect (s : CPU) :
    next s = {(s.put 20#5 (s.reg 20#5 + 1#64)) with pc := s.pc - 20#64} := by
  simp (config := {decide := true}) [next, increment, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem status_effect (s : CPU) :
    testStatus.step s = s.advance (if s.reg 10#5 = 0 then 2 else 8) := by
  simp [testStatus, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.advance]
  split <;> rename_i link
  all_goals rw [show s.reg 0#5 = 0#64 from reg_zero s] at link
  all_goals simp [link]

def promote (ops : List Crypto.HMACSHA256.RISCV64.Op) : List Op :=
  ops.map (fun i => .core (.core i))

private theorem promote_execute (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    execute (promote ops) s = runOps ops s := by
  unfold promote execute runOps
  simp only [List.foldl_map]
  rfl

def entryArgs : List Op := [move 19 12, move 18 10, countLoad, scalar (.addi 20 0 0) 2]

def copiedArgs (s : CPU) : CPU :=
  ((((s.put 19#5 (s.reg 12#5)).put 18#5 (s.reg 10#5)).put 9#5 (countWord s)).put 20#5 0).advance 8

theorem entry_args_effect (s : CPU) :
    execute entryArgs s = copiedArgs s := by
  simp (config := {decide := true}) [copiedArgs, entryArgs, countLoad, countWord, countArea, execute, move, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, reg_advance, reg_put]
  simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s, Crypto.RISCV64.Width.load, Arm64.Memory.readSized]

def entered (s : CPU) := copiedArgs (enteredFrame .key s)

theorem frame_effect (s : CPU) : execute (promote (enterCode .key)) s = enteredFrame .key s := by
  have witness := enter_frame .key s
  unfold runRange at witness
  rw [entered_decoded, Option.map_some] at witness
  rw [promote_execute, Option.some.inj witness]

theorem enter_effect (s : CPU) : execute enter s = entered s := by
  have shape : enter = promote (enterCode .key) ++ entryArgs := by decide +kernel
  rw [shape, execute_append, frame_effect, entry_args_effect]
  rfl

def returned (s : CPU) := restoredFrame .key s

theorem leave_effect (s : CPU) : execute leave s = returned s := by
  have shape : leave = promote (returnCode .key) := by decide +kernel
  have witness := return_frame .key s
  unfold runRange at witness
  rw [returned_decoded, Option.map_some] at witness
  rw [shape, promote_execute, Option.some.inj witness]
  rfl

end Crypto.Kzg.BlobToPoly.RISCV64
