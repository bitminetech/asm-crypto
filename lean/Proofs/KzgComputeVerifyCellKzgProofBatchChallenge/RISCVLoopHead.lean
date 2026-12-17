import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Phase
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVScreened
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVBounds
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

structure Working (s : CPU) (b : Buffers) (q : Request) (k : Nat) : Prop where
  ready : b.Ready q
  payload : b.Payload q s.mem
  table : b.Built q s.mem k
  commitments : s.reg 9#5 = b.commitments.data
  commitmentIndices : s.reg 18#5 = b.commitmentIndices.data
  cellIndices : s.reg 19#5 = b.cellIndices.data
  cells : s.reg 20#5 = b.cells.data
  proofs : s.reg 21#5 = b.proofs.data
  dest : s.reg 22#5 = b.request.base
  result : s.reg 23#5 = b.challenge
  m : s.reg 24#5 = BitVec.ofNat 64 q.m
  n : s.reg 25#5 = BitVec.ofNat 64 q.n

def cursor (s : CPU) : Phase → Addr
  | .index => s.reg 6#5
  | _ => s.reg 26#5

structure AtHead (s : CPU) (b : Buffers) (q : Request) (p : Phase) (i : Nat) : Prop where
  data : Working s b q (p.filled q i)
  position : cursor s p = BitVec.ofNat 64 i
  bound : i ≤ p.count q

variable {s u : CPU} {b : Buffers} {q : Request}

theorem LengthInputs.start (a : LengthInputs s b q) (v : b.Ready q) :
    Placed s (installed s) b q ∧ AtHead (installed s) b q .commit 0 := by
  obtain ⟨p,raw,built⟩ := a.place v
  exact ⟨p,⟨⟨v,raw,built,p.commitments,p.commitmentIndices,p.cellIndices,p.cells,p.proofs,
    p.dest,p.result,p.m,p.n⟩,p.cursor,Nat.zero_le _⟩⟩

#print axioms LengthInputs.start
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
