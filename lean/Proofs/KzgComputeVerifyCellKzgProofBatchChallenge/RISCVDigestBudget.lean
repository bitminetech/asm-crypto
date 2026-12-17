import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEncoderReturn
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
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image}

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def Anchor (s u : CPU) := u.reg 3#5 = s.reg 3#5 ∧ u.reg 4#5 = s.reg 4#5

theorem Anchor.trans (a : Anchor s u) (d : Anchor u v) : Anchor s v :=
  ⟨d.1.trans a.1,d.2.trans a.2⟩

theorem Anchor.of_fixed (a : u.reg 3#5 = s.reg 3#5 ∧ u.reg 4#5 = s.reg 4#5) : Anchor s u := a

def digestBudget (q : Request) : Nat :=
  15 + ((transcriptOps q.m q.n).length + 3 + Crypto.RISCV64.callSteps (48 + 48 * q.m + 2112 * q.n) +
    3 + Crypto.Kzg.FrFromDigest.RISCV64.stepBound + returnOps.length)

namespace DigestArgs.Sent
variable {a : Sent r entries tick x y v} {m : DigestImage r image}
    {k : Nat} (h : a.Wide m k es z)

include h
theorem Wide.anchor : Anchor x.cpu z.cpu := by
  apply (Anchor.of_fixed a.held.platform).trans
  exact ⟨h.result.value.fixed 3#5 (by decide),h.result.value.fixed 4#5 (by decide)⟩

theorem Wide.budget : (record es).length ≤ digestBudget q := by
  rw [Iteration.record_length]
  refine h.bound.trans (le_of_eq ?_)
  have count : (a.ready m).args.entries.size = q.n := a.pending.input.size
  have commits : (a.ready m).args.commitments.size = q.m := rfl
  have len : (a.ready m).args.sha.bytes.size = 48 + 48 * q.m + 2112 * q.n := by
    rw [CellChallenge.Inputs.sha,CellChallenge.message_size,count,commits]
  unfold instructionBound
  rw [len,count,commits]
  rfl

#print axioms Wide.anchor
#print axioms Wide.budget
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
