import Proofs.BlsG1Add.RISCVStandardSelectLoop
import Proofs.BlsG1Add.ARMInfinityMemory

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (Op scalar execute execute_append)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands DataOperand data_grants_append observations run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside read_stores infinityWord)

def fillWord : List Op :=
  [scalar (.load .double 28 29 0#64) 4,
   scalar (.store .double 28 30 0#64) 4,
   scalar (.store .double 28 30 48#64) 4,
   scalar (.store .double 0 30 96#64) 4]

def moveFill : List Op :=
  [scalar (.addi 29 29 8#64) 2, scalar (.addi 30 30 8#64) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-22#64)) 4]

def fillCode := fillWord ++ moveFill

theorem exact_fill : checkFragment riscvSelectInstructions 178 (aesOps fillCode) = true := by
  decide +kernel

def fillMemory (s : CPU) :=
  let m := s.mem
  let p := s.reg 30#5
  let word := m.read64 (s.reg 29#5)
  (((m.write64 p word).write64 (p+48#64) word).write64 (p+96#64) 0#64)

private theorem fill_word_effect (s : CPU) :
    execute fillWord s = {s with
      mem := fillMemory s
      pc := s.pc+16#64
      regs := (s.put 28#5 (s.mem.read64 (s.reg 29#5))).regs} := by
  have zero := show s.reg 0#5 = 0#64 from reg_zero s
  simp [fillWord,fillMemory,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store,reg_put,reg_advance,pc_put,pc_advance,zero,BitVec.add_assoc,CPU.advance,CPU.put,CPU.write]
  simp [CPU.reg,Vector.getElem_set]

structure FillEffect (s t : CPU) : Prop where
  memory : t.mem = fillMemory s
  pool : t.reg 29#5 = s.reg 29#5+8#64
  dst : t.reg 30#5 = s.reg 30#5+8#64
  count : t.reg 7#5 = s.reg 7#5-1#64
  pc : t.pc = if s.reg 7#5 = 1#64 then s.pc+26#64 else s.pc
  stable : ∀ r : Reg, r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r

private theorem dec_once (x : Addr) : x + 18446744073709551615#64 = x-1#64 := by bv_omega

private theorem branch_done (x : Addr) : x - 1#64 = 0#64 ↔ x = 1#64 := by bv_omega

private theorem changed_pc (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

private def finishFill := scalar (.branch .ne 7 0 (-22#64)) 4

private theorem fill_branch (s : CPU) :
    let t := finishFill.step s
    t.mem = s.mem ∧ t.pc = (if s.reg 7#5 = 0#64 then s.pc+4#64 else s.pc-22#64) ∧
      ∀ r : Reg, t.reg r = s.reg r := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  by_cases done : s.reg 7#5 = 0#64 <;>
    simp [finishFill,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
      zero,done,pc_advance,reg_advance,BitVec.sub_eq_add_neg]
  exact fun r => changed_pc s _ r

private theorem move_head (s : CPU) :
    let u := execute (moveFill.take 3) s
    u.mem = s.mem ∧ u.pc = s.pc+6#64 ∧ u.reg 29#5 = s.reg 29#5+8#64 ∧
    u.reg 30#5 = s.reg 30#5+8#64 ∧ u.reg 7#5 = s.reg 7#5-1#64 ∧
      ∀ r : Reg, r ≠ 7#5 → r ≠ 29#5 → r ≠ 30#5 → u.reg r = s.reg r := by
  simp [moveFill,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
    pc_put,pc_advance,BitVec.add_assoc,dec_once]
  intro r a b c
  by_cases zero : r = 0#5 <;> simp [zero,a,b,c,show s.reg 0#5 = 0#64 from reg_zero s]

private theorem moving (s : CPU) :
    let t := execute moveFill s
    t.mem = s.mem ∧ t.reg 29#5 = s.reg 29#5+8#64 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧
      t.reg 7#5 = s.reg 7#5-1#64 ∧
      t.pc = (if s.reg 7#5 = 1#64 then s.pc+10#64 else s.pc-16#64) ∧
      ∀ r : Reg, r ≠ 7#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r := by
  let u := execute (moveFill.take 3) s
  have h : execute moveFill s = finishFill.step u := rfl
  obtain ⟨mem,pc,pool,dst,count,saved⟩ := move_head s
  obtain ⟨mem',pc',regs⟩ := fill_branch u
  rw [h]
  refine ⟨mem'.trans mem,(regs _).trans pool,(regs _).trans dst,(regs _).trans count,?_,
    fun r a b c => (regs _).trans (saved _ a b c)⟩
  rw [pc',show u.reg 7#5 = _ from count,show u.pc = _ from pc]
  simp only [branch_done]
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem fill_effect (s : CPU) : FillEffect s (execute fillCode s) := by
  let t := execute fillWord s
  have h := fill_word_effect s
  have mem : t.mem = fillMemory s := congrArg CPU.mem h
  have pc : t.pc = s.pc+16#64 := congrArg CPU.pc h
  have stable (r : Reg) (away : r ≠ 28#5) : t.reg r = s.reg r := by
    change (execute fillWord s).reg r = _
    rw [h,show ({s with mem := fillMemory s,pc := s.pc+16#64,regs := (s.put 28#5
      (s.mem.read64 (s.reg 29#5))).regs} : CPU).reg r =
      (s.put 28#5 (s.mem.read64 (s.reg 29#5))).reg r from rfl]
    by_cases zz : r = 0#5 <;> simp [reg_put,away,zz,show s.reg 0#5 = 0#64 from reg_zero s]
  obtain ⟨a,b,c,d,e,f⟩ := moving t
  rw [fillCode,execute_append]
  refine ⟨a.trans mem,?_,?_,?_,?_,fun r h₇ h₂₈ h₂₉ h₃₀ => (f r h₇ h₂₉ h₃₀).trans (stable r h₂₈)⟩
  · rw [b,stable _ (by decide)]
  · rw [c,stable _ (by decide)]
  · rw [d,stable _ (by decide)]
  · rw [e,pc,stable _ (by decide)]
    simp [BitVec.add_assoc,BitVec.add_sub_cancel]

end Crypto.BlsG1Add.Standard.RISCV64
