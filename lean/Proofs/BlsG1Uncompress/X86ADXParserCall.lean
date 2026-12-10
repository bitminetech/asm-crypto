import Proofs.BlsG1Uncompress.X86ADXParserReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

def adxParserCall : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (Crypto.BlsG1Uncompress.ADX.x86FromBytesDelta - 0x18a - 5))), 5⟩

theorem adx_parse_call_decode : Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions 0x18a =
    some adxParserCall := by decide +kernel

theorem adx_parse_call_effect {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x18a#64) (live : s.ms = none)
    (canonicalTarget : canonical (adxParseAt base) = true) :
    step adxParserCall s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x18f#64)
      rip := adxParseAt base } := by
  have resume : s.rip + 5#64 = base + 0x18f#64 := by rw [pc, BitVec.add_assoc]; rfl
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (Crypto.BlsG1Uncompress.ADX.x86FromBytesDelta - 0x18a - 5) = adxParseAt base := by
    rw [resume]
    simp only [adxParseAt, Crypto.BlsG1Uncompress.ADX.x86FromBytesDelta, BitVec.add_assoc]
    bv_omega
  unfold adxParserCall
  rw [step_call_rel _ live (by rw [dest]; exact canonicalTarget), dest, resume]
  rfl

theorem adx_parse_call_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x18a#64)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (live : s.ms = none)
    (grants : Crypto.HMACSHA256.X86_64.PermittedAccesses rights s adxParserCall
      [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay (adxWrapperFamily base) rights s
      [(s.rip, adxParserCall, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step adxParserCall s) := by
  have fetched := Crypto.X86_64.FieldReplay.fetch_loaded image pc (by decide : 0x18a < 2 ^ 64) adx_parse_call_decode
  have observe : Crypto.BlsFpNeg.X86_64.localAccesses s adxParserCall =
      some [⟨true, s.regs.get .rsp - 8#64, 8⟩] := rfl
  exact .step (family := adxWrapperFamily base) (r := ()) live fetched
    (.call _) observe grants (.nil _)

theorem adx_parse_call_paired {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x18a#64) (pcT : t.rip = base + 0x18a#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (imageS : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (grantS : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsS s adxParserCall
      [⟨true, s.regs.get .rsp - 8#64, 8⟩])
    (grantT : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsT t adxParserCall
      [⟨true, t.regs.get .rsp - 8#64, 8⟩]) :
    ∃ events, LinkedReplay (adxWrapperFamily base) rightsS s events (step adxParserCall s) ∧
      LinkedReplay (adxWrapperFamily base) rightsT t events (step adxParserCall t) := by
  have sameEvents : ([(s.rip, adxParserCall, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] : List Event) =
      [(t.rip, adxParserCall, [⟨true, t.regs.get .rsp - 8#64, 8⟩])] := by rw [pcS, pcT, stack]
  exact ⟨_, adx_parse_call_linked s pcS imageS liveS grantS, sameEvents.symm ▸ adx_parse_call_linked t pcT imageT liveT grantT⟩

end Crypto.BlsG1Uncompress.X86_64
