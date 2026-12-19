import Proofs.BlsCoreVerifyPoint.RISCVBlock

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64
open Crypto.BlsCoreVerifyPoint.Image

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment observations observations_length runDecoded run_append)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem body_checked (c : Chunk) :
    checkFragment c.body copyCycle = true := by
  cases c <;> decide +kernel

theorem setup_paired {base : Addr} (site : Chunk) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 site.start) (pcT : t.pc = base + BitVec.ofNat 64 site.start)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 7 ∧ Replay base s events (execute site.setup s) ∧
      Replay base t events (execute site.setup t) := by
  have grants (u : CPU) : DataGrants site.setup u := by
    apply DataGrants.no_memory
    cases site <;> decide +kernel
  have left := fragment_replay (setup_checked site) pcS imageS entryS (grants s)
  have right := fragment_replay (setup_checked site) pcT imageT entryT (grants t)
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have flow := public_fragment (ops := site.setup) (selected := []) (by cases site <;> decide +kernel) same
  rw [← flow.1] at right
  exact ⟨_, (by rw [observations_length]; cases site <;> decide), left, right⟩

#print axioms body_checked
#print axioms setup_paired

end Crypto.BlsCoreVerifyPoint.RISCV64
