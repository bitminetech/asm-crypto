import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetRange

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Table (Prefix)
open Accumulator (area)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : CPU} {log : Events}

open Clear (index index_effect index_trace)
open EthLib.Cryptography.Bls (Fr)

theorem Range.index_path (r : Range c l v s log t) (g : Grants c .index t) :
    Path c t (observations (code .index) t) (index t) := by
  exact replay .index _ r.pc r.image g

theorem Range.sum_index (r : Range c l v s log t) :
    (index t).reg 26 = (area l v).base := by
  rw [← r.sum]
  simp (config := {decide := true}) [index,Clear.code,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

theorem Range.zero (r : Range c l v s log t) (b : Clear.Bank l v p u t)
    (i : Nat) (hi : i < 64) :
    BatchInverse.residue (index t).mem (Accumulator.cell l v i).base = FrInverse.encodeValue (0 : Fr) := by
  have frame := (b.room.space.unpublished (b.index_frame)).2.1
  have bounds := Accumulator.location b.room hi
  refine Eq.trans (BatchInverse.scalar_same bounds.1 rfl ?_) (Accumulator.zero r.clear.zero hi)
  exact fun q hit => frame q ((Accumulator.usable b.room).inside q (bounds.2 q hit))

theorem Range.outside (r : Range c l v s log t) (b : Clear.Bank l v p u t)
    (q : Address) (free : ¬(stack u).full.Contains q) (away : ¬(area l v).Contains q) :
    (index t).mem.cells q = s.mem.cells q :=
  (b.index_frame q free).trans (Accumulator.outside b.room r.clear q away)

#print axioms Range.index_path
#print axioms Range.sum_index
#print axioms Range.zero
#print axioms Range.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
