import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderLook

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
open Crypto.RISCV64 (Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift br)


theorem watch (s : CPU) :
    observations (code .compare) s =
      [[.fetch s.pc 4],[.fetch (s.pc + 4#64) 2],
       [.fetch (s.pc + 6#64) 4,.read (slot s - 8#64) .double],
       [.fetch (s.pc + 10#64) 4,.read (slot s) .double],[.fetch (s.pc + 14#64) 4]] := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,slot,Op.step,ins,lift,br,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]

#print axioms watch
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
