import Proofs.BlsPsi2.RISCVSelectMany

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU reg_put reg_advance reg_write pc_put pc_advance pc_write
  memory_put memory_advance memory_write reg_zero)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsPsi2.RISCVScalar (andWords loadWord saveWord addImmediate load_step store_step and_step step_addi)

def normalPrefix : List Op :=
  [loadWord 10 14 0,andWords 10 10 15,saveWord 10 13 0,
    addImmediate 14 14 8 2,addImmediate 13 13 8 2,addImmediate 12 12 (-1#64) 2]

def zeroPrefix : List Op :=
  [saveWord 10 13 0,addImmediate 13 13 8 2,addImmediate 12 12 (-1#64) 2]

def normalizeBranch : Op := .core (scalar (.branch .ne 12 0 (-12#64)) 2)
def zeroBranch : Op := .core (scalar (.branch .ne 12 0 (-6#64)) 2)

theorem normal_images :
    checkFragment riscvInstructions 178 (normalPrefix ++ [normalizeBranch]) = true ∧
    checkFragment riscvInstructions 196 (zeroPrefix ++ [zeroBranch]) = true := by decide +kernel

structure NormalWord (s t : CPU) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 13) (s.mem.read64 (s.reg 14) &&& s.reg 15)
  dst : t.reg 13 = s.reg 13+8#64
  src : t.reg 14 = s.reg 14+8#64
  count : t.reg 12 = s.reg 12-1#64
  mask : t.reg 15 = s.reg 15
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc+12#64

structure ZeroWord (s t : CPU) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 13) 0#64
  dst : t.reg 13 = s.reg 13+8#64
  count : t.reg 12 = s.reg 12-1#64
  value : t.reg 10 = 0#64
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc+6#64

set_option maxRecDepth 16000 in
theorem normal_prefix (s : CPU) : NormalWord s (runDecoded normalPrefix s) := by
  constructor <;>
    simp (config := {decide := true}) only [normalPrefix,runDecoded,List.foldl_cons,List.foldl_nil,
      load_step,store_step,and_step,step_addi,reg_put,reg_advance,reg_write,
      pc_advance,pc_put,pc_write,memory_put,memory_advance,memory_write,if_pos,if_neg,BitVec.add_zero,
      BitVec.add_assoc,BitVec.sub_eq_add_neg]
  all_goals first | rfl | simp only [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero]

set_option maxRecDepth 16000 in
theorem zero_prefix (s : CPU) (value : s.reg 10 = 0#64) : ZeroWord s (runDecoded zeroPrefix s) := by
  constructor <;>
    simp (config := {decide := true}) only [zeroPrefix,runDecoded,List.foldl_cons,List.foldl_nil,
      store_step,step_addi,reg_put,reg_advance,reg_write,
      pc_advance,pc_put,pc_write,memory_put,memory_advance,memory_write,if_pos,if_neg,BitVec.add_zero,
      BitVec.add_assoc,BitVec.sub_eq_add_neg,value]
  all_goals first | rfl | simp only [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero]

theorem normalize_branch (s : CPU) :
    normalizeBranch.step s = if s.reg 12 = 0 then s.advance 2 else {s with pc := s.pc-12#64} := by
  change (if s.reg 12 != s.reg 0 then {s with pc := s.pc+(-12#64)} else s.advance 2) = _
  rw [reg_zero]
  by_cases h : s.reg 12 = 0 <;> simp [h,BitVec.sub_eq_add_neg]

theorem zero_branch (s : CPU) :
    zeroBranch.step s = if s.reg 12 = 0 then s.advance 2 else {s with pc := s.pc-6#64} := by
  change (if s.reg 12 != s.reg 0 then {s with pc := s.pc+(-6#64)} else s.advance 2) = _
  rw [reg_zero]
  by_cases h : s.reg 12 = 0 <;> simp [h,BitVec.sub_eq_add_neg]

end Crypto.BlsPsi2.RISCV64
