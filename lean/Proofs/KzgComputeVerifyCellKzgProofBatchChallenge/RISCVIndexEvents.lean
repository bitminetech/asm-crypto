import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexScan
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

namespace IndexMark
open Crypto.Baseline (Address Region)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.RISCV64 (Access)

variable {s u : CPU} {b : Buffers} {q : Request} {base : Address}

def events (b : Buffers) (pc _sp : Address) : IndexMark q → Trace
  | .test _ => [[.fetch pc 4]]
  | .check i => [[.fetch pc 4],[.fetch (pc+4#64) 2],
      [.fetch (pc+6#64) 4,.read (b.commitmentIndices.item 8 i.val).base .double],
      [.fetch (pc+10#64) 4]]
  | .back _ => [[.fetch pc 2],[.fetch (pc+2#64) 2]]

theorem observes (j : IndexMark q) (a : j.enabled b s) :
    j.block.trace s = events b s.pc (s.reg 2#5) j := by
  cases j with
  | test k =>
    change AtHead s b q .index k at a
    rw [block,Block.trace,Block.code,indexExit_bytes]
    rfl
  | check i =>
    change AtHead s b q .index i.val at a
    have ptr := a.data.commitmentIndices
    have cur : s.reg 6#5 = BitVec.ofNat 64 i.val := a.position
    have address : (BitVec.ofNat 64 i.val <<< 3) + b.commitmentIndices.data =
        (b.commitmentIndices.item 8 i.val).base :=
      (BitVec.add_comm _ _).trans (b.commitmentIndices.shifted _ 3)
    rw [block,Block.trace,Block.code,readIndex_bytes,indexBad_bytes]
    simp (config := {decide := true}) [events,readIndexOps,indexBadOps,observations,scalar,
      Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      BitVec.add_assoc,ptr,cur,address]
  | back i =>
    rw [block,Block.trace,Block.code,indexNext_bytes,indexBack_bytes]
    rfl

#print axioms observes
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
