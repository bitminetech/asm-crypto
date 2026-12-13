import Proofs.BlsPsi.RISCVRealCopyAdmission
import Proofs.BlsPsi2.RISCVSetup

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_advance pc_put pc_advance memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsPsi2.RISCVScalar (addImmediate step_addi)
open Crypto.BlsPsi2.RISCV64 (addressUpper upper_effect moveReg move_effect)

def multiplierSetup : List Op := [addressUpper 19 28672#64,addImmediate 19 19 (-776#64) 4]
def negateSetup (y : Bool) : List Op :=
  [addImmediate 10 2 (coordinateOffset y+48#64) 2,addImmediate 11 2 240#64 2]
def multiplySetup (y : Bool) : List Op :=
  [if y then addImmediate 10 19 96#64 4 else moveReg 10 19,
   addImmediate 11 2 192#64 2, if y then addImmediate 12 2 96#64 2 else moveReg 12 2]

theorem multiplier_checked : checkFragment riscvInstructions 72 multiplierSetup = true := by decide +kernel
theorem negate_checked (y : Bool) :
    checkFragment riscvInstructions (if y then 152 else 106) (negateSetup y) = true := by
  cases y <;> decide +kernel

theorem multiply_checked (y : Bool) :
    checkFragment riscvInstructions (if y then 160 else 114) (multiplySetup y) = true := by
  cases y <;> decide +kernel

theorem multiplier_form (s : CPU) :
    let t := runDecoded multiplierSetup s
    t.reg 19 = s.pc+27896#64 ∧ t.pc = s.pc+8#64 ∧ t.mem = s.mem ∧
      t.reg 2 = s.reg 2 := by
  simp (config := {decide := true}) only [multiplierSetup,runDecoded,List.foldl_cons,List.foldl_nil,
    upper_effect,step_addi,reg_put,reg_advance,pc_put,pc_advance,if_pos,if_neg,BitVec.add_assoc]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem negate_arguments (s : CPU) (y : Bool) :
    let t := runDecoded (negateSetup y) s
    t.reg 11 = s.reg 2+240#64 ∧ t.reg 10 = s.reg 2+coordinateOffset y+48#64 ∧
    t.pc = s.pc+4#64 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 := by
  cases y <;> simp (config := {decide := true}) only [negateSetup,coordinateOffset,runDecoded,List.foldl_cons,
    List.foldl_nil,step_addi,reg_put,reg_advance,pc_put,pc_advance,if_pos,if_neg,
    BitVec.add_zero,BitVec.add_assoc,true_and] <;> first | trivial | (repeat constructor <;> first | rfl | trivial)

theorem multiply_arguments (s : CPU) (y : Bool) :
    let t := runDecoded (multiplySetup y) s
    t.reg 12 = s.reg 2+coordinateOffset y ∧ t.reg 10 = s.reg 19+coordinateOffset y ∧
    t.reg 11 = s.reg 2+192#64 ∧ t.pc = s.pc+(if y then 8#64 else 6#64) ∧
    t.mem = s.mem ∧ t.reg 2 = s.reg 2 := by
  cases y <;> simp (config := {decide := true}) only [multiplySetup,coordinateOffset,runDecoded,List.foldl_cons,
    List.foldl_nil,step_addi,move_effect,reg_put,reg_advance,pc_put,pc_advance,if_pos,if_neg,
    BitVec.add_zero,BitVec.add_assoc,true_and] <;> first | trivial | (repeat constructor <;> first | rfl | trivial)

end Crypto.BlsPsi.RISCV64
