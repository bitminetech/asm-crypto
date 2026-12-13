import Proofs.BlsPsi2.RISCVSetup

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded DataGrants)
open Crypto.BlsPsi2.RISCVScalar (step_addi)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment Replay Loaded fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)

structure ArgumentFacts (s t : CPU) (bytes : Addr) : Prop where
  pc : t.pc = s.pc+bytes
  mem : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  point : t.reg 9 = s.reg 9
  mask : t.reg 18 = s.reg 18

set_option maxRecDepth 14000 in
theorem affine_arguments (s : CPU) :
    let t := runDecoded affineArgs s
    ArgumentFacts s t 4#64 ∧ t.reg 10 = s.reg 9 ∧ t.reg 11 = s.reg 2 := by
  constructor
  · constructor <;> simp (config := {decide := true}) only [affineArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      move_effect,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
      if_pos,if_neg,BitVec.add_assoc] <;> rfl
  · constructor <;> simp (config := {decide := true}) only [affineArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      move_effect,reg_put,reg_advance,if_pos,if_neg]

set_option maxRecDepth 14000 in
theorem scale_arguments (s : CPU) :
    let t := runDecoded scaleArgs s
    ArgumentFacts s t 14#64 ∧ t.reg 12 = s.reg 9+192#64 ∧ t.reg 10 = s.reg 2 ∧
      t.reg 11 = s.pc+27770#64 := by
  dsimp only
  constructor
  · constructor <;> simp (config := {decide := true}) only [scaleArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      move_effect,step_addi,upper_effect,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
      if_pos,if_neg,BitVec.add_assoc] <;> rfl
  · simp (config := {decide := true}) only [scaleArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      move_effect,step_addi,upper_effect,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
      if_pos,if_neg,BitVec.add_assoc,true_and]
    exact ⟨rfl,rfl⟩

set_option maxRecDepth 14000 in
theorem neg_arguments (s : CPU) :
    let t := runDecoded negArgs s
    ArgumentFacts s t 6#64 ∧ t.reg 11 = s.reg 9+192#64 ∧ t.reg 10 = s.reg 2+96#64 := by
  dsimp only
  constructor
  · constructor <;> simp (config := {decide := true}) only [negArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      step_addi,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
      if_pos,if_neg,BitVec.add_assoc] <;> rfl
  · constructor <;> simp (config := {decide := true}) only [negArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      step_addi,reg_put,reg_advance,if_pos,if_neg] <;> rfl

set_option maxRecDepth 14000 in
theorem select_arguments (s : CPU) (y : Bool) :
    let t := runDecoded (selectArgs y) s
    ArgumentFacts s t (if y then 12#64 else 10#64) ∧
      t.reg 13 = (if y then s.reg 9+96#64 else s.reg 9) ∧ t.reg 14 = s.reg 9+192#64 ∧
      t.reg 15 = s.reg 18 ∧ t.reg 12 = 12#64 := by
  cases y <;> dsimp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    constructor
    · constructor <;> simp (config := {decide := true}) only [selectArgs,if_true,if_false,Bool.false_eq_true,
        runDecoded,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,move_effect,step_addi,
        immediate_effect,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
        if_pos,if_neg,BitVec.add_assoc] <;> rfl
    · simp (config := {decide := true}) only [selectArgs,if_true,if_false,Bool.false_eq_true,
        runDecoded,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,move_effect,step_addi,
        immediate_effect,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
        if_pos,if_neg,BitVec.add_assoc,true_and]
      all_goals repeat first | trivial | rfl | constructor

end Crypto.BlsPsi2.RISCV64
