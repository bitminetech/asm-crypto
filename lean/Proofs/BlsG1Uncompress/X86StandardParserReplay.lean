import Proofs.BlsG1Uncompress.X86StandardParserFamily
import Proofs.BlsG1Neg.X86CopyTrace
import Proofs.BlsFpFromBytes.X86StandardTrace
import Proofs.BlsG1Uncompress.X86StandardArguments

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem paired_parser_reject_after_wrapper {base : Val} {s t : Cpu}
    {left right : Crypto.BlsFpFromBytes.StandardX86_64.Invocation (standardParseAt base)}
    {front : List Event}
    (prefixS : LinkedReplay (wrapperFamily base) left.authority s front left.cpu)
    (prefixT : LinkedReplay (wrapperFamily base) right.authority t front right.cpu)
    (same : Crypto.BlsFpFromBytes.StandardX86_64.SamePublic left right)
    (badS : ¬left.valid) (badT : ¬right.valid) :
    ∃ events, LinkedReplay (standardParserFamily base) left.authority s events (Crypto.BlsFpFromBytes.StandardX86_64.rejection left.cpu) ∧
      LinkedReplay (standardParserFamily base) right.authority t events (Crypto.BlsFpFromBytes.StandardX86_64.rejection right.cpu) := by
  obtain ⟨a, b, runS⟩ := Crypto.BlsFpFromBytes.StandardX86_64.reject_path left badS
  obtain ⟨c, d, runT⟩ := Crypto.BlsFpFromBytes.StandardX86_64.reject_path right badT
  have matching := Crypto.BlsFpFromBytes.StandardX86_64.public_reject same badS badT runS runT
  have childS := child_standard_parser_family runS.linked
  have childT := child_standard_parser_family runT.linked
  rw [← matching] at childT
  exact ⟨front ++ (a ++ b), (wrapper_standard_parser_family prefixS).append childS,
    (wrapper_standard_parser_family prefixT).append childT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem paired_parser_accept_after_wrapper {base : Val} {s t : Cpu}
    {left right : Crypto.BlsFpFromBytes.StandardX86_64.Invocation (standardParseAt base)}
    {front : List Event}
    (prefixS : LinkedReplay (wrapperFamily base) left.authority s front left.cpu)
    (prefixT : LinkedReplay (wrapperFamily base) right.authority t front right.cpu)
    (same : Crypto.BlsFpFromBytes.StandardX86_64.SamePublic left right)
    (validS : left.valid) (validT : right.valid) :
    ∃ events, LinkedReplay (standardParserFamily base) left.authority s events (Crypto.BlsFpFromBytes.StandardX86_64.finished left.cpu) ∧
      LinkedReplay (standardParserFamily base) right.authority t events (Crypto.BlsFpFromBytes.StandardX86_64.finished right.cpu) := by
  have readyS := Crypto.BlsFpFromBytes.StandardX86_64.call_ready left validS
  have readyT := Crypto.BlsFpFromBytes.StandardX86_64.call_ready right validT
  obtain ⟨a, b, c, d, runS⟩ := Crypto.BlsFpFromBytes.StandardX86_64.accept_path left validS readyS
  obtain ⟨e, f, g, h, runT⟩ := Crypto.BlsFpFromBytes.StandardX86_64.accept_path right validT readyT
  have matching := Crypto.BlsFpFromBytes.StandardX86_64.public_accept same validS validT runS runT
  have childS := child_standard_parser_family runS.linked
  have childT := child_standard_parser_family runT.linked
  rw [← matching] at childT
  exact ⟨front ++ (a ++ b ++ Crypto.BlsFpFromBytes.StandardX86_64.edgeEvents left.cpu ++ c ++ d),
    (wrapper_standard_parser_family prefixS).append childS, (wrapper_standard_parser_family prefixT).append childT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem parse_call_decode : Crypto.X86_64.FieldReplay.decodeAt decodeChunk x86Instructions 0x18a =
    some CallSite.parse.call := by decide +kernel

theorem parse_call_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x18a#64)
    (image : Crypto.X86_64.FieldReplay.loaded x86Instructions base s)
    (live : s.ms = none)
    (grants : Crypto.HMACSHA256.X86_64.PermittedAccesses rights s CallSite.parse.call
      [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay (wrapperFamily base) rights s
      [(s.rip, CallSite.parse.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step CallSite.parse.call s) := by
  have fetched := Crypto.X86_64.FieldReplay.fetch_loaded image pc (by decide : 0x18a < 2 ^ 64) parse_call_decode
  have observe : Crypto.BlsFpNeg.X86_64.localAccesses s CallSite.parse.call =
      some [⟨true, s.regs.get .rsp - 8#64, 8⟩] := rfl
  exact .step (family := wrapperFamily base) (r := ()) live fetched
    (.call _) observe grants (.nil _)

theorem parse_call_paired {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x18a#64) (pcT : t.rip = base + 0x18a#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (imageS : Crypto.X86_64.FieldReplay.loaded x86Instructions base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded x86Instructions base t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (grantS : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsS s CallSite.parse.call
      [⟨true, s.regs.get .rsp - 8#64, 8⟩])
    (grantT : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsT t CallSite.parse.call
      [⟨true, t.regs.get .rsp - 8#64, 8⟩]) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsS s events (step CallSite.parse.call s) ∧
      LinkedReplay (wrapperFamily base) rightsT t events (step CallSite.parse.call t) ∧ events.length = 1 := by
  have sameEvents : ([(s.rip, CallSite.parse.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] : List Event) =
      [(t.rip, CallSite.parse.call, [⟨true, t.regs.get .rsp - 8#64, 8⟩])] := by rw [pcS, pcT, stack]
  exact ⟨_, parse_call_linked s pcS imageS liveS grantS, sameEvents.symm ▸ parse_call_linked t pcT imageT liveT grantT, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem parse_arguments_checked : checkFragment 0x17e standardParserArgs = true := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem parse_arguments_observations (a b : Cpu) (liveA : a.ms = none) (liveB : b.ms = none)
    (samePc : a.rip = b.rip) :
    Crypto.BlsG1Neg.X86_64.observations standardParserArgs a =
      Crypto.BlsG1Neg.X86_64.observations standardParserArgs b := by
  simp (config := {decide := true}) [standardParserArgs, Crypto.BlsG1Neg.X86_64.observations,
    Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, liveA, liveB, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc, samePc]

theorem parse_arguments_paired {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x17e#64) (pcT : t.rip = base + 0x17e#64)
    (imageS : Crypto.X86_64.FieldReplay.loaded x86Instructions base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded x86Instructions base t)
    (codeS : Crypto.BlsG1Neg.X86_64.CodeAuthority x86Instructions base rightsS)
    (codeT : Crypto.BlsG1Neg.X86_64.CodeAuthority x86Instructions base rightsT)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (grantsS : DataGrants rightsS standardParserArgs s)
    (grantsT : DataGrants rightsT standardParserArgs t) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsS s events (Crypto.ChaCha20.X86_64.execute standardParserArgs s) ∧
      LinkedReplay (wrapperFamily base) rightsT t events (Crypto.ChaCha20.X86_64.execute standardParserArgs t) ∧ events.length = standardParserArgs.length := by
  obtain ⟨a, runS⟩ := wrapper_replay parse_arguments_checked pcS imageS codeS grantsS (standard_parser_prepared s liveS).live
  obtain ⟨b, runT⟩ := wrapper_replay parse_arguments_checked pcT imageT codeT grantsT (standard_parser_prepared t liveT).live
  have same : a = b := by rw [Crypto.BlsG1Neg.X86_64.replay_observes runS,
    Crypto.BlsG1Neg.X86_64.replay_observes runT, parse_arguments_observations s t liveS liveT (pcS.trans pcT.symm)]
  exact ⟨a, replay_linked runS, same.symm ▸ replay_linked runT, by rw [Crypto.BlsG1Neg.X86_64.replay_observes runS, wrapper_observations_length]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem parse_setup_call_paired {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x17e#64) (pcT : t.rip = base + 0x17e#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (imageS : Crypto.X86_64.FieldReplay.loaded x86Instructions base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded x86Instructions base t)
    (codeS : Crypto.BlsG1Neg.X86_64.CodeAuthority x86Instructions base rightsS)
    (codeT : Crypto.BlsG1Neg.X86_64.CodeAuthority x86Instructions base rightsT)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (argsS : DataGrants rightsS standardParserArgs s)
    (argsT : DataGrants rightsT standardParserArgs t)
    (callS : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsS
      (Crypto.ChaCha20.X86_64.execute standardParserArgs s) CallSite.parse.call
      [⟨true, (Crypto.ChaCha20.X86_64.execute standardParserArgs s).regs.get .rsp - 8#64, 8⟩])
    (callT : Crypto.HMACSHA256.X86_64.PermittedAccesses rightsT
      (Crypto.ChaCha20.X86_64.execute standardParserArgs t) CallSite.parse.call
      [⟨true, (Crypto.ChaCha20.X86_64.execute standardParserArgs t).regs.get .rsp - 8#64, 8⟩]) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsS s events
      (step CallSite.parse.call (Crypto.ChaCha20.X86_64.execute standardParserArgs s)) ∧
      LinkedReplay (wrapperFamily base) rightsT t events
      (step CallSite.parse.call (Crypto.ChaCha20.X86_64.execute standardParserArgs t)) ∧ events.length = 3 := by
  let a := Crypto.ChaCha20.X86_64.execute standardParserArgs s
  let b := Crypto.ChaCha20.X86_64.execute standardParserArgs t
  have factsS := standard_parser_prepared s liveS
  have factsT := standard_parser_prepared t liveT
  obtain ⟨front, runS, runT, countArgs⟩ := parse_arguments_paired s t pcS pcT imageS imageT codeS codeT liveS liveT argsS argsT
  have atS : a.rip = base + 0x18a#64 := by rw [factsS.pc, pcS, BitVec.add_assoc]; rfl
  have atT : b.rip = base + 0x18a#64 := by rw [factsT.pc, pcT, BitVec.add_assoc]; rfl
  have stack' : a.regs.get .rsp = b.regs.get .rsp := factsS.stack.trans (stack.trans factsT.stack.symm)
  have loadedS := runS.keeps_code ⟨codeS.code, codeS.separate⟩ imageS
  have loadedT := runT.keeps_code ⟨codeT.code, codeT.separate⟩ imageT
  obtain ⟨back, callRunS, callRunT, countCall⟩ := parse_call_paired a b atS atT stack' loadedS loadedT factsS.live factsT.live callS callT
  exact ⟨front ++ back, runS.append callRunS, runT.append callRunT, by rw [List.length_append, countArgs, countCall]; rfl⟩


end Crypto.BlsG1Uncompress.X86_64
