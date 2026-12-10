import Proofs.BlsG1Uncompress.RISCVParserSetup
import Proofs.BlsG1Uncompress.RISCVReplay
import Proofs.AES128CTR.RISCV64PublicFragment
import Proofs.AES128CTR.RISCV64OperandGrants

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem parser_setup_checked : checkFragment 0xfc parserSetup = true := by decide +kernel

theorem parser_setup_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0xfc#64) (pcT : t.pc = base + 0xfc#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute parserSetup s) ∧ Replay base t events (execute parserSetup t) ∧
      PublicFlow [0#5, 2#5, 9#5, 10#5, 11#5, 18#5, 19#5] (execute parserSetup s) (execute parserSetup t) := by
  have dataS : DataGrants parserSetup s := DataGrants.no_memory parserSetup s (by decide +kernel)
  have dataT : DataGrants parserSetup t := DataGrants.no_memory parserSetup t (by decide +kernel)
  have left := fragment_replay parser_setup_checked pcS imageS entryS dataS
  have right := fragment_replay parser_setup_checked pcT imageT entryT dataT
  have flow := public_fragment (ops := parserSetup) (selected := [0#5, 2#5, 9#5, 10#5, 11#5, 18#5, 19#5])
    (by decide +kernel) same
  rw [← flow.1] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right, flow.2⟩

end Crypto.BlsG1Uncompress.RISCV64
