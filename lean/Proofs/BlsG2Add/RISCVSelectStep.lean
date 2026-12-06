import Proofs.BlsG2Add.RISCVSelectCode
import Proofs.BlsG2Add.Output

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar execute_append)

def selectedAt (s : CPU) (offset : Addr) : Addr :=
  let get (r : Reg) := s.mem.read64 (s.reg r + offset)
  let mix (a b m : Addr) := a ^^^ ((b ^^^ a) &&& m)
  mix (mix (mix (mix (get 24#5) (get 29#5) (s.reg 10#5)) (get 28#5) (s.reg 11#5)) (get 9#5) (s.reg 14#5)) (get 18#5) (s.reg 15#5)

def cursorRegisters : List Reg := [24,29,28,9,18,19]

def maskRegisters : List Reg := [10,11,14,15,2,3,4]

structure SelectStep (s t : CPU) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 19#5) (selectedAt s 0)
  pointers : ∀ r ∈ cursorRegisters, t.reg r = s.reg r + 8#64
  preserved : ∀ r ∈ maskRegisters, t.reg r = s.reg r
  count : t.reg 30#5 = s.reg 30#5 - 1#64
  pc : t.pc = if s.reg 30#5 = 1#64 then s.pc+64#64 else s.pc

private theorem minus_one (w : Addr) : w + (-1#64) = 0#64 ↔ w = 1#64 := by
  rw [← BitVec.sub_eq_add_neg]
  bv_omega

private def selectFront := selectCycle.take 18
private def selectRest := selectCycle.drop 18

private theorem select_front (s : CPU) :
    let t := execute selectFront s
    t.mem = s.mem.write64 (s.reg 19#5) (selectedAt s 0) ∧ t.pc = s.pc+46#64 ∧
    ∀ r ∈ (cursorRegisters ++ maskRegisters ++ [30]), t.reg r = s.reg r := by
  simp only [selectFront,selectCycle,selectWith,readQ,writeQ,scalar,execute,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,List.append_assoc,List.cons_append,List.nil_append,
    List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil,reg_put,reg_advance,pc_advance,pc_put]
  constructor
  · simp [selectedAt,reg_put,reg_advance,pc_put,pc_advance]
  · constructor
    · simp [BitVec.add_assoc]
    · intro r h
      have noM : r ≠ 13#5 := by
        intro eq
        subst r
        exact (show (13#5 : Reg) ∉ _ by decide) h
      have noN : r ≠ 12#5 := by
        intro eq
        subst r
        exact (show (12#5 : Reg) ∉ _ by decide) h
      have write_reg (s : CPU) (mem : Crypto.RISCV64.Memory) : (s.write mem).reg r = s.reg r := rfl
      have nonzero : r ≠ 0#5 := by
        intro eq
        subst r
        exact (show (0#5 : Reg) ∉ _ by decide) h
      simp [write_reg,reg_put,reg_advance,pc_advance,pc_put,noM,noN,nonzero]

private def selectAdvance := selectRest.take 7

private theorem advance_effect (s : CPU) :
    let t := execute selectAdvance s
    t.mem = s.mem ∧ t.pc = s.pc+14#64 ∧ t.reg 30#5 = s.reg 30#5 - 1#64 ∧
    (∀ r ∈ cursorRegisters, t.reg r = s.reg r+8#64) ∧ (∀ r ∈ maskRegisters, t.reg r = s.reg r) := by
  dsimp only
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [selectAdvance,selectRest,selectCycle,selectWith,imm,execute,scalar,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc]
  · simp [selectAdvance,selectRest,selectCycle,selectWith,imm,execute,scalar,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,reg_advance,pc_put,pc_advance,BitVec.sub_eq_add_neg]
  · intro r h
    simp only [cursorRegisters,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [selectAdvance,selectRest,selectCycle,selectWith,imm,execute,scalar,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,reg_advance,pc_put,pc_advance,BitVec.sub_eq_add_neg]
  · intro r h
    simp only [maskRegisters,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [selectAdvance,selectRest,selectCycle,selectWith,imm,execute,scalar,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,reg_advance,pc_put,pc_advance,BitVec.sub_eq_add_neg]

private theorem select_back (s : CPU) :
    execute [scalar (.branch .ne 30 0 (-60#64)) 4] s =
      if s.reg 30#5 = 0#64 then s.advance 4 else {s with pc := s.pc-60#64} := by
  simp [scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,show s.reg 0#5 = 0#64 from reg_zero s,BitVec.sub_eq_add_neg]

attribute [local irreducible] execute

private theorem select_advanced (t mid : CPU)
    (advance : mid.mem = t.mem ∧ mid.pc = t.pc+14#64 ∧ mid.reg 30#5 = t.reg 30#5 - 1#64 ∧
      (∀ r ∈ cursorRegisters, mid.reg r = t.reg r+8#64) ∧ (∀ r ∈ maskRegisters, mid.reg r = t.reg r)) :
    let out := execute [scalar (.branch .ne 30 0 (-60#64)) 4] mid
    out.mem = t.mem ∧ out.reg 30#5 = t.reg 30#5 - 1#64 ∧
    out.pc = (if t.reg 30#5 = 1#64 then t.pc+18#64 else t.pc-46#64) ∧
    (∀ r ∈ cursorRegisters, out.reg r = t.reg r + 8#64) ∧ (∀ r ∈ maskRegisters, out.reg r = t.reg r) := by
  obtain ⟨mem,pc,cnt,ptr,regs⟩ := advance
  have test : mid.reg 30#5 = 0#64 ↔ t.reg 30#5 = 1#64 := by rw [cnt]; bv_omega
  dsimp only
  rw [select_back]
  by_cases last : t.reg 30#5 = 1#64
  · rw [if_pos (test.mpr last),if_pos last]
    refine ⟨mem,cnt,?_,ptr,regs⟩
    change mid.pc+4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · rw [if_neg (fun h => last (test.mp h)),if_neg last]
    refine ⟨mem,cnt,?_,ptr,regs⟩
    change mid.pc-60#64 = _
    rw [pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    bv_omega

theorem select_cycle_effect (s : CPU) : SelectStep s (execute selectCycle s) := by
  let t := execute selectFront s
  let out := execute selectRest t
  have split : selectCycle = selectFront ++ selectRest := rfl
  rw [split,execute_append]
  have prepared := select_front s
  have advance : selectRest = selectAdvance ++ [scalar (.branch .ne 30 0 (-60#64)) 4] := rfl
  have advanced :
      out.mem = t.mem ∧ out.reg 30#5 = t.reg 30#5 - 1#64 ∧
      out.pc = (if t.reg 30#5 = 1#64 then t.pc+18#64 else t.pc-46#64) ∧
      (∀ r ∈ cursorRegisters, out.reg r = t.reg r + 8#64) ∧
      (∀ r ∈ maskRegisters, out.reg r = t.reg r) := by
    unfold out
    rw [advance,execute_append]
    exact select_advanced t _ (advance_effect t)
  have remaining : t.reg 30#5 = s.reg 30#5 := prepared.2.2 30#5 (by decide)
  refine ⟨advanced.1.trans prepared.1,?_,?_,advanced.2.1.trans (congrArg (· - 1#64) remaining),?_⟩
  · intro r h
    have field : r ∈ cursorRegisters ++ maskRegisters ++ [30] :=
      List.mem_append_left _ (List.mem_append_left _ h)
    exact (advanced.2.2.2.1 r h).trans (congrArg (·+8#64) (prepared.2.2 r field))
  · intro r h
    have field : r ∈ cursorRegisters ++ maskRegisters ++ [30] :=
      List.mem_append_left _ (List.mem_append_right _ h)
    exact (advanced.2.2.2.2 r h).trans (prepared.2.2 r field)
  · have loc : t.pc = s.pc+46#64 := prepared.2.1
    rw [advanced.2.2.1,remaining,loc]
    split <;> simp [BitVec.add_assoc,BitVec.add_sub_cancel]

end Crypto.BlsG2Add.RISCV64
