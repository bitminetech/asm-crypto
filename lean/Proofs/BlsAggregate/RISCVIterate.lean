import Proofs.BlsAggregate.RISCVGate
import Proofs.BlsAggregate.RISCVArgs
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregate.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def advance := [scalar (.addi 19 19 96) 4,scalar (.addi 20 20 (-1)) 2]
def testBack := [scalar (.branch .ne 20 0 (-32)) 4]
theorem iterate_bytes : iterate = advance ++ testBack := by decide +kernel

theorem test_effect (s : CPU) :
    let t := execute testBack s
    t.regs = s.regs ∧ t.mem = s.mem ∧
    t.pc = s.pc + if s.reg 20 = 0#64 then 4#64 else -32#64 := by
  by_cases h : s.regs[20] = 0#64
  all_goals simp (config := {decide := true}) [testBack,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h]

theorem advance_effect (s : CPU) :
    let t := execute advance s
    t.reg 19#5 = s.reg 19#5 + 96#64 ∧ t.reg 20#5 = s.reg 20#5 - 1#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧ t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [advance,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem iterate_effect (s : CPU) :
    let t := execute iterate s
    t.reg 19#5 = s.reg 19#5 + 96#64 ∧ t.reg 20#5 = s.reg 20#5 - 1#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧ t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.pc = s.pc + if s.reg 20#5 - 1#64 = 0#64 then 10#64 else -26#64 := by
  let u := execute advance s
  have eq : execute iterate s = execute testBack u := by
    simp only [iterate_bytes,u,execute,List.foldl_append]
  obtain ⟨a,b,c,l,rgt,d,e,f⟩ := advance_effect s
  obtain ⟨regs,mem,pc⟩ := test_effect u
  have r (i) : (execute testBack u).reg i = u.reg i := by simp only [CPU.reg,regs]
  rw [eq]
  refine ⟨(r _).trans a,(r _).trans b,(r _).trans c,(r _).trans l,(r _).trans rgt,mem.trans d,(r _).trans e,?_⟩
  have cnt : u.reg 20 = s.reg 20#5 - 1#64 := b
  have site : u.pc = s.pc + 6#64 := f
  rw [pc,site,cnt]
  split <;> rw [BitVec.add_assoc] <;> rfl

#print axioms iterate_bytes
#print axioms test_effect
#print axioms advance_effect
#print axioms iterate_effect

end Crypto.BlsAggregate.RISCV64
