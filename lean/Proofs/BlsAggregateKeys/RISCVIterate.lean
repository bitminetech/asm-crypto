import Proofs.BlsAggregateKeys.RISCVSetup
import Proofs.BlsAggregateKeys.RISCVArgs
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)


def advance := [scalar (.addi 19 19 48) 4,scalar (.addi 20 20 (-1)) 2]
def testBack := [scalar (.branch .ne 20 0 (-44)) 4]
theorem iterate_bytes : iterate = advance ++ testBack := by decide +kernel

theorem test_effect (s : CPU) :
    let t := execute testBack s
    t.regs = s.regs ∧ t.mem = s.mem ∧
    t.pc = s.pc + if s.reg 20 = 0#64 then 4#64 else -44#64 := by
  by_cases h : s.regs[20] = 0#64
  all_goals simp (config := {decide := true}) [testBack,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h,BitVec.add_assoc]

theorem advance_effect (s : CPU) :
    let t := execute advance s
    t.reg 19#5 = s.reg 19#5 + 48#64 ∧ t.reg 20#5 = s.reg 20#5 - 1#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [advance,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem iterate_effect (s : CPU) :
    let t := execute iterate s
    t.reg 19#5 = s.reg 19#5 + 48#64 ∧ t.reg 20#5 = s.reg 20#5 - 1#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.pc = s.pc + if s.reg 20#5 - 1#64 = 0#64 then 10#64 else -38#64 := by
  let u := execute advance s
  have eq : execute iterate s = execute testBack u := by
    simp only [iterate_bytes,u,execute,List.foldl_append]
  obtain ⟨a,b,c,d,e,f⟩ := advance_effect s
  obtain ⟨regs,mem,pc⟩ := test_effect u
  have r (i) : (execute testBack u).reg i = u.reg i := by simp only [CPU.reg,regs]
  rw [eq]
  refine ⟨(r _).trans a,(r _).trans b,(r _).trans c,mem.trans d,(r _).trans e,?_⟩
  have cnt : u.reg 20 = s.reg 20#5 - 1#64 := b
  have site : u.pc = s.pc + 6#64 := f
  rw [pc,site,cnt]
  split <;> rw [BitVec.add_assoc] <;> rfl

end Crypto.BlsAggregateKeys.RISCV64
