import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVScreenReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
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

open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Access memoryEvent)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace Placement

theorem trace_same (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.pc = u.pc) :
    Block.request.trace s = Block.request.trace u := by
  rw [Block.trace,Block.trace,Block.code,request_bytes]
  simp (config := {decide := true}) [observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      BitVec.add_assoc,
      requestOps,pos,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,a.dest,
      c.commitments,c.commitmentIndices,c.cellIndices,c.cells,c.proofs,c.dest]

theorem preserved (s : CPU) :
    (installed s).reg 3#5 = s.reg 3#5 ∧ (installed s).reg 4#5 = s.reg 4#5 := by
  have reg_write (t : CPU) (m : Arm64.Memory) (r : Reg) : (t.write m).reg r = t.reg r := rfl
  rw [installed,request_bytes]
  simp (config := {decide := true}) [requestOps,run,Crypto.X25519.Invert.RISCV64.scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,reg_put,reg_write]

#print axioms preserved
#print axioms trace_same
end Placement
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
