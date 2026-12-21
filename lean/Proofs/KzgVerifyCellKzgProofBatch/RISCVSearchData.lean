import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchControl
import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block

open Crypto.RISCV64 (CPU Instruction Width Branch)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def slot (s : CPU) := s.mem.read64 (s.reg 2) + (cursor s <<< 3)
def destination (s : CPU) := s.mem.read64 (s.reg 2 + 8#64) + (row s <<< 3)

theorem fetch_effect (s : CPU) :
    let t := out .fetch s
    t.pc = s.pc + 10#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem ∧
    second t = second s ∧ row t = row s ∧ first t = s.mem.read64 (slot s) := by
  simp (config := {decide := true}) [out,ops,load,row,second,Arrays.Keep,execute,
    slot,first,cursor,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem insert_effect (s : CPU) :
    let t := out .insert s
    t.pc = s.pc + 18#64 ∧ Arrays.Keep s t ∧
    t.mem = (s.mem.write64 (slot s) (second s)).write64 (s.reg 2 + 88#64) (cursor s + 1) ∧
    second t = second s ∧ row t = row s := by
  simp (config := {decide := true}) [out,ops,load,row,second,Arrays.Keep,execute,
    slot,cursor,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store,BitVec.add_assoc]

theorem publish_effect (s : CPU) :
    let t := out .publish s
    t.pc = s.pc + 14#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem.write64 (destination s) (index s) ∧
    second t = second s ∧ row t = row s := by
  simp (config := {decide := true}) [out,ops,load,row,second,Arrays.Keep,execute,
    destination,index,addr,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store,BitVec.add_assoc]

theorem reset_effect (s : CPU) :
    let t := out .reset s
    t.pc = s.pc + 2#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem.write64 (addr s) 0 ∧
    second t = second s ∧ row t = row s := by
  simp (config := {decide := true}) [out,ops,row,second,Arrays.Keep,execute,
    addr,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store]

theorem advance_effect (s : CPU) :
    let t := out .advance s
    t.pc = s.pc + (-56#64) ∧ Arrays.Keep s t ∧
    t.mem = s.mem.write64 (addr s) (index s + 1) ∧
    second t = second s ∧ row t = row s := by
  simp (config := {decide := true}) [out,ops,load,row,second,Arrays.Keep,execute,
    addr,index,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store,BitVec.add_assoc]

#print axioms fetch_effect
#print axioms insert_effect
#print axioms publish_effect
#print axioms reset_effect
#print axioms advance_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block
