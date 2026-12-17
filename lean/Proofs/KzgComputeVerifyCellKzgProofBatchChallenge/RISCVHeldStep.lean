import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHeldFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVTestSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVNextSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}

theorem Unchanged.held (a : Unchanged s u) (root : CPU) (b : Buffers)
    : HeldFrame root b s u :=
  HeldFrame.same b root a.memory ⟨a.gp,a.tp⟩

namespace Iteration
variable {i : Fin (j.size q)} {root : CPU}

private theorem args_fixed (j : Iteration) (u : CPU) :
    let v := (itemBlock j.phase).eval u
    v.reg 3#5 = u.reg 3#5 ∧ v.reg 4#5 = u.reg 4#5 := by
  cases j <;> simp only [phase,itemBlock,Block.eval,Block.code,commitArgs_bytes,
    proofArgs_bytes,parseArgs_bytes] <;>
    simp (config := {decide := true}) [commitArgsOps,proofArgsOps,parseArgsOps,run,Crypto.X25519.Invert.RISCV64.scalar,Op.step,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      reg_advance,reg_put]

theorem args_held (e : EntryData root b q fixed)
    (a : Compared s u b q j.phase i.val) (pos : Located base (itemBlock j.phase) u)
    : HeldFrame root b u ((itemBlock j.phase).eval u) := by
  have ready := a.head.data.ready
  have lt : i.val < j.phase.count q := by rw [← j.count_eq ready.lengths];exact i.isLt
  have platform := args_fixed j u
  cases j with
  | commit =>
    exact HeldFrame.store e ready i (a.commit_args (i := i)).1.written platform
  | proof =>
    have eq := (a.proof_args (i := ⟨i.val,lt⟩)).1.written
    exact HeldFrame.same b root eq platform
  | cell =>
    have eq := (a.parse_args (i := ⟨i.val,lt⟩) (base := base) pos).1.unchanged
    exact HeldFrame.same b root eq platform

theorem advance_held (j : Iteration) (s : CPU) (root : CPU) (b : Buffers) :
    HeldFrame root b s (advanceLoop s j.phase) := by
  have unchanged (n : Addr) : HeldFrame root b s (increment s 26 n) := by
    refine HeldFrame.same b root rfl ?_
    simp (config := {decide := true}) [increment,CPU.reg,CPU.put]
  cases j <;> simp only [phase,advanceLoop,commit_advance,proof_advance,cell_advance] <;>
    exact unchanged _

#print axioms args_held
#print axioms advance_held
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
