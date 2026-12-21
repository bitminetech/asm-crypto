import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchData
import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block

open Crypto.RISCV64 (CPU Instruction Width Branch)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.RISCV64 (Access)

def accesses (s : CPU) : Part → List (List Access)
  | .reset => [[.fetch (s.pc + 0#64) 2,.write (addr s) .double]]
  | .test => [[.fetch (s.pc + 0#64) 2,.read (addr s) .double],[.fetch (s.pc + 2#64) 2,.read (s.reg 2 + 88#64) .double],[.fetch (s.pc + 4#64) 4]]
  | .fetch => [[.fetch (s.pc + 0#64) 2,.read (s.reg 2) .double],[.fetch (s.pc + 2#64) 4],[.fetch (s.pc + 6#64) 2],[.fetch (s.pc + 8#64) 2,.read (slot s) .double]]
  | .advance => [[.fetch (s.pc + 0#64) 2,.read (addr s) .double],[.fetch (s.pc + 2#64) 2],[.fetch (s.pc + 4#64) 2,.write (addr s) .double],[.fetch (s.pc + 6#64) 2]]
  | .insert => [[.fetch (s.pc + 0#64) 2,.read (s.reg 2) .double],[.fetch (s.pc + 2#64) 4],[.fetch (s.pc + 6#64) 2],[.fetch (s.pc + 8#64) 4,.write (slot s) .double],[.fetch (s.pc + 12#64) 4],[.fetch (s.pc + 16#64) 2,.write (s.reg 2 + 88#64) .double]]
  | .publish => [[.fetch (s.pc + 0#64) 2,.read (addr s) .double],[.fetch (s.pc + 2#64) 2,.read (s.reg 2 + 8#64) .double],[.fetch (s.pc + 4#64) 4],[.fetch (s.pc + 8#64) 2],[.fetch (s.pc + 10#64) 4,.write (destination s) .double]]

theorem trace (p : Part) (s : CPU) :
    observations (ops p) s = (accesses s p) := by
  cases p <;> simp (config := {decide := true}) [ops,accesses,observations,load,
    addr,slot,cursor,destination,row,Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store,BitVec.add_assoc]

#print axioms trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block
