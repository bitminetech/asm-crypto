import Proofs.BlsG1Uncompress.RISCVParserSetupReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)

def parserTarget (base : Addr) : Addr := base + BitVec.ofInt 64 riscvFromBytesDelta
def parserResume (base : Addr) : Addr := base + 0x104#64
def parserCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvFromBytesDelta - 0x100)))))

theorem parser_call_checked : checkFragment 0x100 [parserCall] = true := by decide +kernel

theorem parser_call_effect (base : Addr) (s : CPU) (pc : s.pc = base + 0x100#64) :
    parserCall.step s = {s.put 1#5 (parserResume base) with pc := parserTarget base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvFromBytesDelta - 0x100)} = _
  have destination : s.pc + BitVec.ofInt 64 (riscvFromBytesDelta - 0x100) = parserTarget base := by
    rw [pc, parserTarget, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
  have next : s.pc + 4#64 = parserResume base := by
    simp [pc, parserResume, BitVec.add_assoc]
  rw [destination, next]

theorem parser_call_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x100#64) (pcT : t.pc = base + 0x100#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events {s.put 1#5 (parserResume base) with pc := parserTarget base} ∧
      Replay base t events {t.put 1#5 (parserResume base) with pc := parserTarget base} := by
  have dataS : DataGrants [parserCall] s := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [parserCall] t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay parser_call_checked pcS imageS entryS dataS
  have right := fragment_replay parser_call_checked pcT imageT entryT dataT
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have flow := public_fragment (ops := [parserCall]) (selected := []) (by decide +kernel) same
  rw [← flow.1] at right
  change Replay base s _ (parserCall.step s) at left
  change Replay base t _ (parserCall.step t) at right
  rw [parser_call_effect base s pcS] at left
  rw [parser_call_effect base t pcT] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right⟩

end Crypto.BlsG1Uncompress.RISCV64
