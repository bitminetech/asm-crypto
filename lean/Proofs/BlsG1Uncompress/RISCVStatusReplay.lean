import Proofs.BlsG1Uncompress.RISCVParserSetupReplay
import Proofs.BlsG1Uncompress.RISCVStatusBranch

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def StatusSite.offset : StatusSite → Nat
  | .parse => 0x104
  | .sqrt => 0x132

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem status_checked (site : StatusSite) : checkFragment site.offset [site.branch] = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem status_paired {base : Addr} (site : StatusSite) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (same : PublicFlow [0#5, 2#5, 9#5, 10#5, 18#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, Replay base s events (execute [site.branch] s) ∧ Replay base t events (execute [site.branch] t) ∧
      PublicFlow [0#5, 2#5, 9#5, 10#5, 18#5, 19#5] (execute [site.branch] s) (execute [site.branch] t) := by
  have dataS : DataGrants [site.branch] s := by
    apply DataGrants.no_memory
    cases site <;> decide +kernel
  have dataT : DataGrants [site.branch] t := by
    apply DataGrants.no_memory
    cases site <;> decide +kernel
  have left := fragment_replay (status_checked site) pcS imageS entryS dataS
  have right := fragment_replay (status_checked site) pcT imageT entryT dataT
  have flow := public_fragment (ops := [site.branch]) (selected := [0#5, 2#5, 9#5, 10#5, 18#5, 19#5])
    (by cases site <;> decide +kernel) same
  rw [← flow.1] at right
  exact ⟨_, left, right, flow.2⟩

end Crypto.BlsG1Uncompress.RISCV64
