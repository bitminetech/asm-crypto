import Proofs.BlsPsi2.RISCVCode
import Proofs.BlsPsi2.Select
import Proofs.BlsFp2Sqrt.RISCVSelect

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_advance reg_write pc_put pc_advance pc_write
  memory_put memory_advance memory_write reg_zero)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2Sqrt.RISCV64 (xorWords andWords loadWord saveWord addImmediate load_step store_step
  xor_step and_step step_addi)

def selectPrefix : List Op :=
  [loadWord 10 13 0,loadWord 11 14 0,xorWords 11 11 10,andWords 11 11 15,xorWords 10 10 11,
    saveWord 10 13 0,addImmediate 13 13 8 2,addImmediate 14 14 8 2,addImmediate 12 12 (-1#64) 2]

def loopBack : Op := .core (scalar (.branch .ne 12 0 (-18#64)) 2)
def selection : List Op := selectPrefix ++ [loopBack]

theorem selection_images : checkFragment riscvInstructions 98 selection = true ∧
    checkFragment riscvInstructions 140 selection = true := by decide +kernel

structure WordSelected (s out : CPU) (finite : Bool) : Prop where
  memory : out.mem = s.mem.write64 (s.reg 13)
    (s.mem.read64 (if finite then s.reg 14 else s.reg 13))
  dst : out.reg 13 = s.reg 13 + 8#64
  src : out.reg 14 = s.reg 14 + 8#64
  count : out.reg 12 = s.reg 12 - 1#64
  mask : out.reg 15 = s.reg 15
  point : out.reg 9 = s.reg 9
  stack : out.reg 2 = s.reg 2
  pc : out.pc = s.pc+18#64

set_option maxRecDepth 16000 in
theorem select_prefix (s : CPU) (finite : Bool) (mask : s.reg 15 = finiteMask finite) :
    WordSelected s (runDecoded selectPrefix s) finite := by
  constructor <;>
    simp (config := {decide := true}) only [selectPrefix,runDecoded,List.foldl_cons,List.foldl_nil,
      load_step,store_step,xor_step,and_step,step_addi,reg_put,reg_advance,reg_write,
      pc_advance,pc_put,pc_write,memory_put,memory_advance,memory_write,if_pos,if_neg,BitVec.add_zero,
      BitVec.add_assoc,BitVec.sub_eq_add_neg]
  · simp only [show (0 : Addr) = 0#64 from rfl,BitVec.add_zero,mask]
    rw [BitVec.xor_comm (s.mem.read64 (s.reg 14))]
    change s.mem.write64 (s.reg 13)
      (selectWord (s.mem.read64 (s.reg 13)) (s.mem.read64 (s.reg 14)) (finiteMask finite)) = _
    rw [select_word]
    cases finite <;> rfl
  all_goals rfl

theorem branch_step (s : CPU) :
    loopBack.step s = if s.reg 12 = 0 then s.advance 2 else {s with pc := s.pc-18#64} := by
  change (if s.reg 12 != s.reg 0 then {s with pc := s.pc+(-18#64)} else s.advance 2) = _
  rw [reg_zero]
  by_cases h : s.reg 12 = 0 <;> simp [h,BitVec.sub_eq_add_neg]

end Crypto.BlsPsi2.RISCV64
