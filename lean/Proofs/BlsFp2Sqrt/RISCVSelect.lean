import Proofs.BlsFp2Sqrt.RISCVCompareRun
import Proofs.BlsFp2Sqrt.WordSelection

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_advance reg_write pc_put pc_advance pc_write
  memory_put memory_advance memory_write)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2Sqrt (mask select_word swap_words)

def xorWords (dst a b : Reg) : Op := .core (scalar (.xor dst a b) 2)
def andWords (dst a b : Reg) : Op := .core (scalar (.and dst a b) 2)
def loadWord (dst src : Reg) (off : Addr) : Op := .core (scalar (.load .double dst src off) 2)
def saveWord (src dst : Reg) (off : Addr) : Op := .core (scalar (.store .double src dst off) 2)

def chooseDelta : List Op :=
  [loadWord 14 11 0#64, loadWord 10 12 0#64, xorWords 10 10 14, andWords 10 10 15, xorWords 14 14 10,
    saveWord 14 11 0#64, addImmediate 11 11 8#64 2, addImmediate 12 12 8#64 2, addImmediate 13 13 (-1#64) 2]

def deltaBranch : Op := .core (scalar (.branch .ne 13 0 (-18#64)) 2)

def chooseRoot : List Op :=
  [loadWord 14 11 0#64, loadWord 15 11 48#64, move 10 14, xorWords 10 10 15, andWords 10 10 8,
    xorWords 14 14 10, xorWords 15 15 10, saveWord 14 12 0#64, saveWord 15 12 48#64,
    addImmediate 11 11 8#64 2, addImmediate 12 12 8#64 2, addImmediate 13 13 (-1#64) 2]

def rootBranch : Op := .core (scalar (.branch .ne 13 0 (-24#64)) 2)

theorem selection_image :
    checkFragment riscvInstructions 186 (chooseDelta ++ [deltaBranch]) = true ∧
    checkFragment riscvInstructions 298 (chooseRoot ++ [rootBranch]) = true := by
  decide +kernel

theorem load_step (s : CPU) (d r : Reg) (off : Addr) :
    (loadWord d r off).step s = (s.advance 2).put d (s.mem.read64 (s.reg r + off)) := rfl

theorem store_step (s : CPU) (src dst : Reg) (off : Addr) :
    (saveWord src dst off).step s = (s.advance 2).write (s.mem.write64 (s.reg dst + off) (s.reg src)) := rfl

theorem xor_step (s : CPU) (d a b : Reg) :
    (xorWords d a b).step s = (s.advance 2).put d (s.reg a ^^^ s.reg b) := rfl

theorem and_step (s : CPU) (d a b : Reg) :
    (andWords d a b).step s = (s.advance 2).put d (s.reg a &&& s.reg b) := rfl

theorem select_move_step (s : CPU) (d r : Reg) :
    (move d r).step s = (s.advance 2).put d (s.reg r) := by
  change (s.advance 2).put d (s.reg 0 + s.reg r) = _
  rw [Crypto.RISCV64.reg_zero]
  exact congrArg ((s.advance 2).put d) (BitVec.zero_add (s.reg r))

structure DeltaSelected (s t : CPU) (selectInput : Bool) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 11)
    (if selectInput then s.mem.read64 (s.reg 12) else s.mem.read64 (s.reg 11))
  work : t.reg 11 = s.reg 11 + 8#64
  input : t.reg 12 = s.reg 12 + 8#64
  counter : t.reg 13 = s.reg 13 - 1#64
  mask : t.reg 15 = s.reg 15
  pc : t.pc = s.pc + 18#64

set_option maxRecDepth 15000 in
theorem delta_selected (s : CPU) (choose : Bool) (selected : s.reg 15 = mask choose) :
    DeltaSelected s (runDecoded chooseDelta s) choose := by
  constructor <;>
    simp (config := {decide := true}) only [chooseDelta, runDecoded, List.foldl_cons, List.foldl_nil,
      load_step, store_step, xor_step, and_step, step_addi, reg_put, reg_advance, reg_write,
      pc_advance, pc_put, pc_write, memory_put, memory_advance, memory_write, if_pos, if_neg,
      BitVec.add_zero, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  · rw [selected, BitVec.xor_comm (s.mem.read64 (s.reg 12)), select_word]
  all_goals rfl

structure RootSelected (s t : CPU) (swap : Bool) : Prop where
  memory : t.mem = (s.mem.write64 (s.reg 12)
    (if swap then s.mem.read64 (s.reg 11+48#64) else s.mem.read64 (s.reg 11))).write64
      (s.reg 12+48#64) (if swap then s.mem.read64 (s.reg 11) else s.mem.read64 (s.reg 11+48#64))
  work : t.reg 11 = s.reg 11 + 8#64
  output : t.reg 12 = s.reg 12 + 8#64
  counter : t.reg 13 = s.reg 13 - 1#64
  mask : t.reg 8 = s.reg 8
  pc : t.pc = s.pc + 24#64

set_option maxRecDepth 15000 in
theorem root_selected (s : CPU) (swap : Bool) (selected : s.reg 8 = mask swap) :
    RootSelected s (runDecoded chooseRoot s) swap := by
  constructor <;>
    simp (config := {decide := true}) only [chooseRoot, runDecoded, List.foldl_cons, List.foldl_nil,
      load_step, store_step, xor_step, and_step, select_move_step, step_addi, reg_put, reg_advance, reg_write,
      pc_advance, pc_put, pc_write, memory_put, memory_advance, memory_write, if_pos, if_neg,
      BitVec.add_zero, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  · rw [selected, select_word, BitVec.xor_comm (s.mem.read64 (s.reg 11)), select_word]
  all_goals rfl

end Crypto.BlsFp2Sqrt.RISCV64
