import Proofs.BlsG1Uncompress.RISCVLinkedFrame
import Proofs.BlsG1Uncompress.RISCVFiniteParserRejectPair

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem parser_status_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = parserResume base) (pcT : t.pc = parserResume base)
    (status : s.reg 10#5 = t.reg 10#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute [StatusSite.parse.branch] s) ∧
      Replay base t events (execute [StatusSite.parse.branch] t) ∧
      (execute [StatusSite.parse.branch] s).pc = (execute [StatusSite.parse.branch] t).pc := by
  have checked := status_checked .parse
  have ps : s.pc = base + BitVec.ofNat 64 StatusSite.parse.offset := by simpa [parserResume, StatusSite.offset] using pcS
  have pt : t.pc = base + BitVec.ofNat 64 StatusSite.parse.offset := by simpa [parserResume, StatusSite.offset] using pcT
  have dataS : DataGrants [StatusSite.parse.branch] s := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [StatusSite.parse.branch] t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay checked ps imageS entryS dataS
  have right := fragment_replay checked pt imageT entryT dataT
  have same : PublicFlow [0#5, 10#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact status
  have trace := (public_fragment (ops := [StatusSite.parse.branch]) (selected := []) (by decide +kernel) same).1
  rw [← trace] at right
  refine ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right, ?_⟩
  rw [(route_status .parse s).pc, (route_status .parse t).pc, pcS, pcT, status]

theorem parser_status_reject_pc {base : Addr} (s : CPU)
    (pc : s.pc = parserResume base) (bad : s.reg 10#5 = 10#64) :
    (execute [StatusSite.parse.branch] s).pc = base + 0x1ca#64 := by
  rw [(route_status .parse s).pc, pc, bad]
  simp [StatusSite.displacement, parserResume, BitVec.add_assoc]

theorem parser_status_accept_pc {base : Addr} (s : CPU)
    (pc : s.pc = parserResume base) (good : s.reg 10#5 = 0#64) :
    (execute [StatusSite.parse.branch] s).pc = base + 0x106#64 := by
  rw [(route_status .parse s).pc, pc, good]
  simp [parserResume, BitVec.add_assoc]

end Crypto.BlsG1Uncompress.RISCV64
