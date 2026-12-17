import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDecision
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLengths
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

structure LengthInputs (s : CPU) (b : Buffers) (q : Request) : Prop where
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.reg 9#5 = b.commitments.region.base
  commitmentIndices : s.reg 18#5 = b.commitmentIndices.region.base
  cellIndices : s.reg 19#5 = b.cellIndices.region.base
  cells : s.reg 20#5 = b.cells.region.base
  proofs : s.reg 21#5 = b.proofs.region.base
  dest : s.reg 22#5 = b.request.base
  result : s.reg 23#5 = b.challenge
  m : s.reg 24#5 = BitVec.ofNat 64 q.m
  n : s.reg 25#5 = BitVec.ofNat 64 q.n

structure Unchanged (s u : CPU) : Prop where
  memory : u.mem = s.mem
  stack : u.reg 2#5 = s.reg 2#5
  gp : u.reg 3#5 = s.reg 3#5
  tp : u.reg 4#5 = s.reg 4#5

variable {s u w : CPU} {b : Buffers} {q : Request}

theorem Unchanged.trans (a : Unchanged s u) (c : Unchanged u w) : Unchanged s w :=
  ⟨c.memory.trans a.memory,c.stack.trans a.stack,c.gp.trans a.gp,c.tp.trans a.tp⟩

def beginLengths (s : CPU) := run (sizeA.take 1) s

theorem BlockInputs.begin_lengths (a : BlockInputs s b q) :
    LengthInputs (beginLengths s) b q ∧ Unchanged s (beginLengths s) ∧
    (beginLengths s).pc = s.pc + 2#64 := by
  have dest : s.reg 22#5 + 8#64 = b.request.base := by rw [a.dest];rfl
  have first : beginLengths s = (s.advance 2).put 22#5 (s.reg 22#5 + 8#64) := by
    rw [beginLengths,sizeA_bytes]
    rfl
  rw [first]
  refine ⟨⟨a.headers,a.payload,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨rfl,?_,?_,?_⟩,rfl⟩
  all_goals simp (config := {decide := true}) [reg_put,reg_advance]
  all_goals first | exact a.commitments | exact a.commitmentIndices | exact a.cellIndices |
    exact a.cells | exact a.proofs | exact dest | exact a.result | exact a.m | exact a.n

theorem LengthInputs.next (a : LengthInputs s b q) (value : BitVec 64) (bad : Nat) :
    let u := lengthState s value bad
    LengthInputs u b q ∧ Unchanged s u := by
  dsimp only
  refine ⟨⟨a.headers,a.payload,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨rfl,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [lengthState,reg_put,reg_advance]
  all_goals first | exact a.commitments | exact a.commitmentIndices | exact a.cellIndices |
    exact a.cells | exact a.proofs | exact a.dest | exact a.result | exact a.m | exact a.n

#print axioms BlockInputs.begin_lengths
#print axioms LengthInputs.next
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
