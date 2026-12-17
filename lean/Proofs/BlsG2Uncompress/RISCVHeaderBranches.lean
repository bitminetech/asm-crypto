import Proofs.BlsG2Uncompress.RISCVEntry

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)

inductive HeaderTest where
  | compressed | infinity | infinityHeader

def HeaderTest.code : HeaderTest → List Op
  | .compressed => testCompressed
  | .infinity => testInfinity
  | .infinityHeader => testInfinityHeader

def HeaderTest.taken : HeaderTest → Addr → Prop
  | .compressed, wire => wire &&& 128#64 = 0#64
  | .infinity, wire => wire &&& 64#64 = 0#64
  | .infinityHeader, wire => wire ≠ 192#64

instance (test : HeaderTest) (wire : Addr) : Decidable (test.taken wire) := by
  cases test <;> unfold HeaderTest.taken <;> infer_instance

def HeaderTest.nextOffset : HeaderTest → Addr
  | .compressed => 490#64
  | .infinity => 236#64
  | .infinityHeader => 474#64

structure Routed (s t : CPU) (test : HeaderTest) : Prop where
  pc : t.pc = s.pc + (if test.taken (s.reg 19#5) then test.nextOffset else 8#64)
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem

set_option maxRecDepth 13000 in
set_option maxHeartbeats 3300000 in
theorem route_header (test : HeaderTest) (s : CPU) : Routed s (execute test.code s) test := by
  cases test <;> constructor <;>
    simp (config := {decide := true}) [HeaderTest.code, HeaderTest.taken, HeaderTest.nextOffset, testCompressed,
      testInfinity, testInfinityHeader, execute, insn, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, reg_put, pc_put, pc_advance, reg_advance, BitVec.add_assoc]
  all_goals split <;> simp_all [CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

#print axioms route_header

end Crypto.BlsG2Uncompress.RISCV64
