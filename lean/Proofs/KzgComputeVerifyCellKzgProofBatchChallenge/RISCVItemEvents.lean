import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItems
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64.SailPort

namespace Iteration
variable {s t v u w z : CPU} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {stk : Region} {k : Nat}
open Crypto.RISCV64 (Access Width memoryEvent)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)

theorem inside_slot (ready : b.Ready q) (i : Fin q.m) (p : Address)
    (hit : (b.slot q.m i.val).Contains p) : b.scratch.Contains p :=
  (ready.inside (b.table q.m) (by simp)).2 _ ((ready.slot i).2 p hit)

def argumentsTrace (pc _sp : Address) (b : Buffers) (q : Request) (k : Nat) : Iteration → Trace
  | .commit =>
    [[.fetch (pc) 4],
     [.fetch (pc+4#64) 4],
     [.fetch (pc+8#64) 2],
     [.fetch (pc+10#64) 4],
     [.fetch (pc+14#64) 2],
     [.fetch (pc+16#64) 4],
     [.fetch (pc+20#64) 2],
     [.fetch (pc+22#64) 2],
     [.fetch (pc+24#64) 4,.write (b.slot q.m k).base .double],
     [.fetch (pc+28#64) 4]]
  | .proof =>
    [[.fetch (pc) 4],
     [.fetch (pc+4#64) 4],
     [.fetch (pc+8#64) 2],
     [.fetch (pc+10#64) 4]]
  | .cell =>
    [[.fetch (pc) 4],
     [.fetch (pc+4#64) 4],
     [.fetch (pc+8#64) 2],
     [.fetch (pc+10#64) 4],
     [.fetch (pc+14#64) 4]]

theorem args_observed (a : Compared u s b q j.phase k)
    : (itemBlock j.phase).trace s = j.argumentsTrace s.pc (s.reg 2#5) b q k := by
  have place := a.head.data.dest
  have cur : s.reg 26#5 = BitVec.ofNat 64 k := by cases j <;> exact a.head.position
  cases j with
  | commit =>
    rw [phase,itemBlock,Block.trace,Block.code,commitArgs_bytes]
    simp (config := {decide := true}) [argumentsTrace,commitArgsOps,observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      show s.reg 0#5 = 0 from reg_zero s,BitVec.add_assoc,place,cur,b.reverse_slot q.m k]
  | proof =>
    rw [phase,itemBlock,Block.trace,Block.code,proofArgs_bytes]
    simp (config := {decide := true}) [argumentsTrace,proofArgsOps,observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      show s.reg 0#5 = 0 from reg_zero s,BitVec.add_assoc]
  | cell =>
    rw [phase,itemBlock,Block.trace,Block.code,parseArgs_bytes]
    simp (config := {decide := true}) [argumentsTrace,parseArgsOps,observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      BitVec.add_assoc]

#print axioms args_observed
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
