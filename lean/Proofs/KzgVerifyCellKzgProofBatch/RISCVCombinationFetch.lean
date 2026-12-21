import Proofs.KzgVerifyCellKzgProofBatch.LinearSpace
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)

def word (s : CPU) (i : BitVec 64) := s.mem.read64 (s.reg 2 + i)

def points (s : CPU) : Linear → BitVec 64
  | .proofs | .scaled => word s 24
  | .commitments => word s 16
  | .interpolant => s.reg 9 + 589824#64

def scalars (s : CPU) : Linear → BitVec 64
  | .proofs => word s 40
  | .commitments => word s 48
  | .interpolant => s.reg 26
  | .scaled => word s 64

def dest (s : CPU) (k : Linear) :=
  s.reg 22 + BitVec.ofNat 64 k.result

def countPtr (s : CPU) : Linear → Addr
  | .proofs | .scaled => s.reg 2 + 80#64
  | .commitments => s.reg 2 + 88#64
  | .interpolant => s.pc + 412#64

def bytes : Linear → Addr
  | .interpolant => 36
  | _ => 24


theorem fetched (k : Linear) (s : CPU) :
    let t := execute (fetch k) s
    Arrays.Keep s t ∧ t.pc = s.pc + bytes k ∧
    t.reg 10 = points s k ∧ t.reg 11 = scalars s k ∧
    t.reg 12 = countPtr s k ∧ t.reg 13 = s.reg 18 ∧
    t.reg 14 = dest s k ∧
    t.mem = s.mem.write64 (s.reg 18) (s.reg 20) := by
  cases k <;> simp (config := {decide := true}) [execute,fetch,points,scalars,countPtr,word,dest,
    bytes,Arrays.Keep,gap,Linear.result,add,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,
    CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

theorem initial_effect (s : CPU) :
    let t := execute initial s
    t.pc = s.pc + 16#64 ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧
    t.reg 18 = word s 80 ∧ t.reg 20 = (s.reg 24 <<< 5) + 39208#64 ∧
    t.reg 22 = s.reg 22 ∧ t.reg 24 = s.reg 24 ∧
    t.mem = s.mem.write64 (s.reg 2 + 80#64) (s.reg 24) := by
  simp (config := {decide := true}) [execute,initial,word,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms initial_effect
#print axioms fetched
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
