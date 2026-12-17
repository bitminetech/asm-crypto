import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVGuardRun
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

namespace Counts

theorem effectA (a : BlockInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthA s) :
    LengthInputs (Block.lengthA.eval s) b q ∧ Unchanged s (Block.lengthA.eval s) ∧
      (Block.lengthA.eval s).pc = base + if q.cellIndices.size = q.n then 82#64 else 454#64 := by
  change s.pc = base + 72#64 at pos

  obtain ⟨initial,pre,start⟩ := a.begin_lengths
  rw [pos,BitVec.add_assoc] at start
  rw [Block.eval,Block.code,← firstSize_eq]
  obtain ⟨inputs,keep,step⟩ := initial.stepA v
  refine ⟨inputs,pre.trans keep,?_⟩
  rw [start,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameA (a : BlockInputs s b q) (c : BlockInputs u b q)
    (pos : s.pc = u.pc) :
    Block.lengthA.trace s = Block.lengthA.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeA_bytes,matchA_bytes]
  simp (config := {decide := true}) [observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      BitVec.add_assoc,
      sizeAOps,matchAOps,a.cellIndices,c.cellIndices,pos]

#print axioms effectA
#print axioms sameA

theorem effectB (a : LengthInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthB s) :
    LengthInputs (Block.lengthB.eval s) b q ∧ Unchanged s (Block.lengthB.eval s) ∧
      (Block.lengthB.eval s).pc = base + if q.cells.size = q.n then 90#64 else 454#64 := by
  change s.pc = base + 82#64 at pos
  obtain ⟨inputs,keep,step⟩ := a.stepB v
  refine ⟨inputs,keep,?_⟩
  rw [pos,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameB (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.pc = u.pc) :
    Block.lengthB.trace s = Block.lengthB.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeB_bytes,matchB_bytes]
  simp (config := {decide := true}) [observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,pc_advance,
      sizeBOps,matchBOps,a.cells,c.cells,pos]

#print axioms effectB
#print axioms sameB

theorem effectC (a : LengthInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthC s) :
    LengthInputs (Block.lengthC.eval s) b q ∧ Unchanged s (Block.lengthC.eval s) ∧
      (Block.lengthC.eval s).pc = base + if q.proofs.size = q.n then 98#64 else 454#64 := by
  change s.pc = base + 90#64 at pos
  obtain ⟨inputs,keep,step⟩ := a.stepC v
  refine ⟨inputs,keep,?_⟩
  rw [pos,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameC (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.pc = u.pc) :
    Block.lengthC.trace s = Block.lengthC.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeC_bytes,matchC_bytes]
  simp (config := {decide := true}) [observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,pc_advance,
      sizeCOps,matchCOps,a.proofs,c.proofs,pos]

#print axioms effectC
#print axioms sameC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
