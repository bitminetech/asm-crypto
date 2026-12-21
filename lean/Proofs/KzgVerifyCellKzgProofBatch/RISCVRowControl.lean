import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayPath
import Proofs.KzgVerifyCellKzgProofBatch.Iterate
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Crypto.RISCV64 (CPU Reg Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift add)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def site : Rows → RowSite
  | .commitments => ⟨212,348,352⟩
  | .cells => ⟨354,386,390⟩
  | .proofs => ⟨392,426,430⟩

def test (l : Rows) : List Op := [br .geu 25 24 (site l).exitDelta]
def back (l : Rows) : List Op :=
  [add 25 25 1 2,ins (.jump ((site l).backDelta - 2)) 2]

theorem branch (l : Rows) (s : CPU) :
    execute (test l) s = {s with pc := s.pc +
      if (s.reg 25).toNat < (s.reg 24).toNat then 4#64 else (site l).exitDelta} := by
  simp (config := {decide := true}) [execute,test,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,BitVec.ult,CPU.advance,CPU.reg]
  split <;> simp_all

theorem advance (l : Rows) (s : CPU) :
    execute (back l) s = {s.put 25 (s.reg 25 + 1) with pc := s.pc + (site l).backDelta} := by
  cases l <;> simp (config := {decide := true}) [execute,back,site,RowSite.backDelta,
    add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,BitVec.add_assoc,CPU.advance,CPU.put,CPU.reg]

theorem same_trace (l : Rows) (s t : CPU) (pc : s.pc = t.pc) :
    observations (test l) s = observations (test l) t ∧
    observations (back l) s = observations (back l) t := by
  simp (config := {decide := true}) [observations,test,back,add,br,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,pc]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
