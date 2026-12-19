import Proofs.BlsMillerLoop.RISCVSweep

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)

theorem Sweep.replay (phase : Sweep) {start : CPU} {s : Crypto.RISCV64.CPU}
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 phase.bumpAt) :
    LinkedReplay start.pc s (phase.events s) (phase.advance s) := by
  obtain ⟨first,branch,fits,bound,even⟩ := phase.checks
  let t := execute bump s
  obtain ⟨_,_,pos,_⟩ := bumped s
  have next : t.pc = start.pc + BitVec.ofNat 64 phase.branchAt := by
    unfold t
    rw [pos,pc,BitVec.add_assoc,phase.positions.1]
  have front := fragment_observations first pc loaded ⟨rfl,rfl,trivial⟩
  have place := front.keeps_placement loaded
  have fetch := place.fetch_permitted phase.branchAt 4 next bound even
  have back := step_at place phase.branchAt phase.jump next fits branch
    (by exact Bool.and_eq_true_iff.mpr ⟨fetch,rfl⟩)
  exact front.append back

#print axioms Sweep.replay

end Crypto.BlsMillerLoop.RISCV64
