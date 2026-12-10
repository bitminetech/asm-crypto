import Proofs.BlsG1Uncompress.X86ADXParserReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)


def adxParserFirst : Instr := Crypto.Poly1305.X86_64.leaWord .rdi .rsp 144 8
def adxParserSecond : Instr := Crypto.Poly1305.X86_64.leaWord .rsi .rsp 0 4

theorem adx_parser_first_decode : Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions 0x17e =
    some adxParserFirst := by decide +kernel

theorem adx_parser_second_decode : Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions 0x186 =
    some adxParserSecond := by decide +kernel

theorem adx_parser_first_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x17e#64)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (live : s.ms = none)
    (grants : Crypto.HMACSHA256.X86_64.PermittedAccesses rights s adxParserFirst []) :
    LinkedReplay (adxWrapperFamily base) rights s [(s.rip, adxParserFirst, [])] (step adxParserFirst s) := by
  have fetched := Crypto.X86_64.FieldReplay.fetch_loaded image pc (by decide : 0x17e < 2 ^ 64) adx_parser_first_decode
  have form : Crypto.BlsFpNeg.X86_64.LocalForm adxParserFirst :=
    Crypto.BlsG1Neg.X86_64.wrapper_form (by decide +kernel)
  exact .step (family := adxWrapperFamily base) (r := ()) live fetched (.localInstruction form) rfl grants (.nil _)

theorem adx_parser_second_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x186#64)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (live : s.ms = none)
    (grants : Crypto.HMACSHA256.X86_64.PermittedAccesses rights s adxParserSecond []) :
    LinkedReplay (adxWrapperFamily base) rights s [(s.rip, adxParserSecond, [])] (step adxParserSecond s) := by
  have fetched := Crypto.X86_64.FieldReplay.fetch_loaded image pc (by decide : 0x186 < 2 ^ 64) adx_parser_second_decode
  have form : Crypto.BlsFpNeg.X86_64.LocalForm adxParserSecond :=
    Crypto.BlsG1Neg.X86_64.wrapper_form (by decide +kernel)
  exact .step (family := adxWrapperFamily base) (r := ()) live fetched (.localInstruction form) rfl grants (.nil _)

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

/-- Execute both ADX parser argument instructions and the actual call using
    only the permissions needed for these three observations. -/
theorem adx_parser_setup_call {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x17e#64)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (live : s.ms = none)
    (grant1 : Crypto.HMACSHA256.X86_64.PermittedAccesses rights s adxParserFirst [])
    (grant2 : Crypto.HMACSHA256.X86_64.PermittedAccesses rights (step adxParserFirst s) adxParserSecond [])
    (grantCall : Crypto.HMACSHA256.X86_64.PermittedAccesses rights (step adxParserSecond (step adxParserFirst s)) adxParserCall
      [⟨true, (step adxParserSecond (step adxParserFirst s)).regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay (adxWrapperFamily base) rights s
      [(s.rip, adxParserFirst, []), (s.rip + 8#64, adxParserSecond, []),
       (s.rip + 12#64, adxParserCall, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step adxParserCall (step adxParserSecond (step adxParserFirst s))) := by
  let mid := step adxParserFirst s
  let ready := step adxParserSecond mid
  have first := Crypto.Poly1305.X86_64.lea_word_effect s .rdi .rsp 144 8 live
  change mid = _ at first
  have pcMid : mid.rip = base + 0x186#64 := by rw [first, pc, BitVec.add_assoc]; rfl
  have liveMid : mid.ms = none := by rw [first]; exact live
  have imageMid : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base mid := by
    simpa only [Crypto.X86_64.FieldReplay.loaded, first] using image
  have second := Crypto.Poly1305.X86_64.lea_word_effect mid .rsi .rsp 0 4 liveMid
  change ready = _ at second
  have pcReady : ready.rip = base + 0x18a#64 := by rw [second, pcMid, BitVec.add_assoc]; rfl
  have liveReady : ready.ms = none := by rw [second]; exact liveMid
  have imageReady : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base ready := by
    simpa only [Crypto.X86_64.FieldReplay.loaded, second] using imageMid
  have one := adx_parser_first_linked s pc image live grant1
  have two := adx_parser_second_linked mid pcMid imageMid liveMid grant2
  have three := adx_parse_call_linked ready pcReady imageReady liveReady grantCall
  have result := (one.append two).append three
  have midPc : mid.rip = s.rip + 8#64 := by rw [first]
  have readyPc : ready.rip = s.rip + 12#64 := by rw [second, midPc, BitVec.add_assoc]; rfl
  have readyStack : ready.regs.get .rsp = s.regs.get .rsp := by
    rw [second, first]
    simp (config := {decide := true}) [Regs.get_set_ne]
  simp only [List.singleton_append, List.cons_append, List.nil_append, midPc, readyPc, readyStack] at result
  exact result

theorem adx_parser_setup_call_paired {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x17e#64) (pcT : t.rip = base + 0x17e#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (imageS : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (firstS : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsS s adxParserFirst [])
    (firstT : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsT t adxParserFirst [])
    (secondS : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsS (step adxParserFirst s) adxParserSecond [])
    (secondT : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsT (step adxParserFirst t) adxParserSecond [])
    (callS : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsS (step adxParserSecond (step adxParserFirst s)) adxParserCall
      [⟨true, (step adxParserSecond (step adxParserFirst s)).regs.get .rsp - 8#64, 8⟩])
    (callT : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsT (step adxParserSecond (step adxParserFirst t)) adxParserCall
      [⟨true, (step adxParserSecond (step adxParserFirst t)).regs.get .rsp - 8#64, 8⟩]) :
    ∃ events, LinkedReplay (adxWrapperFamily base) rightsS s events (step adxParserCall (step adxParserSecond (step adxParserFirst s))) ∧
      LinkedReplay (adxWrapperFamily base) rightsT t events (step adxParserCall (step adxParserSecond (step adxParserFirst t))) ∧ events.length = 3 := by
  have left := adx_parser_setup_call s pcS imageS liveS firstS secondS callS
  have right := adx_parser_setup_call t pcT imageT liveT firstT secondT callT
  have samePc : s.rip = t.rip := pcS.trans pcT.symm
  rw [← samePc, ← stack] at right
  exact ⟨_, left, right, rfl⟩

end Crypto.BlsG1Uncompress.X86_64
