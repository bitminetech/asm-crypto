import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMScreen
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

structure PlacementGrants (s : State) (b : Buffers) : Prop where
  r0 : s.mem.canRead (b.commitments.region.base + 8#64) 8 = true
  r1 : s.mem.canRead (b.commitmentIndices.region.base + 8#64) 8 = true
  r2 : s.mem.canRead (b.cellIndices.region.base + 8#64) 8 = true
  r3 : s.mem.canRead (b.cells.region.base + 8#64) 8 = true
  r4 : s.mem.canRead (b.proofs.region.base + 8#64) 8 = true
  w0 : s.mem.canWrite (b.request.base) 8 = true
  w1 : s.mem.canWrite (b.request.base + 8#64) 8 = true
  w2 : s.mem.canWrite (b.request.base + 16#64) 8 = true
  w3 : s.mem.canWrite (b.request.base + 24#64) 8 = true
  w4 : s.mem.canWrite (b.request.base + 32#64) 8 = true
  w5 : s.mem.canWrite (b.request.base + 40#64) 8 = true
  w6 : s.mem.canWrite (b.request.base + 48#64) 8 = true

variable {s u : State} {b : Buffers} {q : Request}

def installed (s : State) := runDecoded request s

theorem LengthInputs.place (a : LengthInputs s b q) (v : b.Ready q)
    (permissions : PlacementGrants s b) :
    let u := installed s
    Placed s u b q ∧ b.Payload q u.mem ∧ b.Built q u.mem 0 := by
  have raw : Raw s b q :=
    ⟨a.headers.lists,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,a.dest,
      a.result,a.m,a.n,
      permissions.r0, permissions.r1, permissions.r2, permissions.r3, permissions.r4,
      permissions.w0, permissions.w1, permissions.w2, permissions.w3, permissions.w4, permissions.w5, permissions.w6⟩
  have placed := request_effect s b q raw
  dsimp only [installed]
  refine ⟨placed,?_⟩
  rw [placed.memory]
  exact v.installed a.payload

#print axioms LengthInputs.place
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
