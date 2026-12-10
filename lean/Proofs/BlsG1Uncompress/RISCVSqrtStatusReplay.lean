import Proofs.BlsG1Uncompress.RISCVParserStatusReplay
import Proofs.BlsG1Uncompress.RISCVSqrtStandardSetup

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem sqrt_status_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = sqrtStandardResume base) (pcT : t.pc = sqrtStandardResume base)
    (status : s.reg 10#5 = t.reg 10#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute [StatusSite.sqrt.branch] s) ∧
      Replay base t events (execute [StatusSite.sqrt.branch] t) ∧
      (execute [StatusSite.sqrt.branch] s).pc = (execute [StatusSite.sqrt.branch] t).pc := by
  have checked := status_checked .sqrt
  have ps : s.pc = base + BitVec.ofNat 64 StatusSite.sqrt.offset := by simpa [sqrtStandardResume, StatusSite.offset] using pcS
  have pt : t.pc = base + BitVec.ofNat 64 StatusSite.sqrt.offset := by simpa [sqrtStandardResume, StatusSite.offset] using pcT
  have dataS : DataGrants [StatusSite.sqrt.branch] s := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [StatusSite.sqrt.branch] t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay checked ps imageS entryS dataS
  have right := fragment_replay checked pt imageT entryT dataT
  have same : PublicFlow [0#5, 10#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact status
  have trace := (public_fragment (ops := [StatusSite.sqrt.branch]) (selected := []) (by decide +kernel) same).1
  rw [← trace] at right
  refine ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right, ?_⟩
  rw [(route_status .sqrt s).pc, (route_status .sqrt t).pc, pcS, pcT, status]

theorem sqrt_status_reject_pc {base : Addr} (s : CPU)
    (pc : s.pc = sqrtStandardResume base) (bad : s.reg 10#5 = 10#64) :
    (execute [StatusSite.sqrt.branch] s).pc = base + 0x1ca#64 := by
  rw [(route_status .sqrt s).pc, pc, bad]
  simp [StatusSite.displacement, sqrtStandardResume, BitVec.add_assoc]

theorem sqrt_status_accept_pc {base : Addr} (s : CPU)
    (pc : s.pc = sqrtStandardResume base) (good : s.reg 10#5 = 0#64) :
    (execute [StatusSite.sqrt.branch] s).pc = base + 0x134#64 := by
  rw [(route_status .sqrt s).pc, pc, good]
  simp [sqrtStandardResume, BitVec.add_assoc]

end Crypto.BlsG1Uncompress.RISCV64
