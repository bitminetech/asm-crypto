import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumCursor

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

open Table (Prefix)

open Crypto.Poly1305.RISCV64 (observations)

open Crypto.RISCV64 (Width)
open Crypto.BlsXmd.RISCV64 (ins lift)

def slot (s : CPU) := s.mem.read64 (s.reg 2 + 8#64) + (s.reg 25 <<< 3)
def found (s : CPU) := execute (code .lookup) s

theorem lookup_effect (s : CPU) :
    let t := found s
    t.pc = s.pc + 12#64 ∧ Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.reg 25 = s.reg 25 ∧ t.reg 6 = s.mem.read64 (slot s) := by
  simp (config := {decide := true}) [found,code,Arrays.Keep,execute,
    slot,Op.step,ins,lift,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem lookup_trace (s : CPU) :
    observations (code .lookup) s = [[.fetch s.pc 2,.read (s.reg 2 + 8#64) .double],
      [.fetch (s.pc + 2#64) 4],[.fetch (s.pc + 6#64) 2],[.fetch (s.pc + 8#64) 4,.read (slot s) .double]] := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    slot,Op.step,ins,lift,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms lookup_effect
#print axioms lookup_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
