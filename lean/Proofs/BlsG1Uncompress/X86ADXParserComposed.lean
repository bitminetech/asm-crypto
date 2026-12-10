import Proofs.BlsG1Uncompress.X86ADXParserCall

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

/-- Local caller facts for the actual ADX parser setup and call. -/
structure ADXParserSetup (base : Val) (s : Cpu) (child : Crypto.BlsFpFromBytes.StandardADXX86_64.Invocation (adxParseAt base)) : Prop where
  pc : s.rip = base + 0x17e#64
  image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s
  live : s.ms = none
  first : Crypto.HMACSHA256.X86_64.PermittedAccesses child.authority s adxParserFirst []
  second : Crypto.HMACSHA256.X86_64.PermittedAccesses child.authority (step adxParserFirst s) adxParserSecond []
  call : Crypto.HMACSHA256.X86_64.PermittedAccesses child.authority (step adxParserSecond (step adxParserFirst s)) adxParserCall
    [⟨true, (step adxParserSecond (step adxParserFirst s)).regs.get .rsp - 8#64, 8⟩]
  entry : child.cpu = step adxParserCall (step adxParserSecond (step adxParserFirst s))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem paired_adx_parser_accept_from_setup {base : Val} {s t : Cpu}
    {left right : Crypto.BlsFpFromBytes.StandardADXX86_64.Invocation (adxParseAt base)}
    (setupS : ADXParserSetup base s left) (setupT : ADXParserSetup base t right)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : Crypto.BlsFpFromBytes.StandardADXX86_64.SamePublic left right)
    (validS : left.valid) (validT : right.valid) :
    ∃ events, LinkedReplay (adxParserFamily base) left.authority s events (Crypto.BlsFpFromBytes.StandardADXX86_64.finished left.cpu) ∧
      LinkedReplay (adxParserFamily base) right.authority t events (Crypto.BlsFpFromBytes.StandardADXX86_64.finished right.cpu) := by
  obtain ⟨_, runS, runT, _⟩ := adx_parser_setup_call_paired s t setupS.pc setupT.pc stack setupS.image setupT.image
    setupS.live setupT.live setupS.first setupT.first setupS.second setupT.second setupS.call setupT.call
  rw [← setupS.entry] at runS
  rw [← setupT.entry] at runT
  exact paired_adx_parser_accept_after_wrapper runS runT same validS validT

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem paired_adx_parser_reject_from_setup {base : Val} {s t : Cpu}
    {left right : Crypto.BlsFpFromBytes.StandardADXX86_64.Invocation (adxParseAt base)}
    (setupS : ADXParserSetup base s left) (setupT : ADXParserSetup base t right)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : Crypto.BlsFpFromBytes.StandardADXX86_64.SamePublic left right)
    (badS : ¬left.valid) (badT : ¬right.valid) :
    ∃ events, LinkedReplay (adxParserFamily base) left.authority s events (Crypto.BlsFpFromBytes.StandardADXX86_64.rejection left.cpu) ∧
      LinkedReplay (adxParserFamily base) right.authority t events (Crypto.BlsFpFromBytes.StandardADXX86_64.rejection right.cpu) := by
  obtain ⟨_, runS, runT, _⟩ := adx_parser_setup_call_paired s t setupS.pc setupT.pc stack setupS.image setupT.image
    setupS.live setupT.live setupS.first setupT.first setupS.second setupT.second setupS.call setupT.call
  rw [← setupS.entry] at runS
  rw [← setupT.entry] at runT
  exact paired_adx_parser_reject_after_wrapper runS runT same badS badT

end Crypto.BlsG1Uncompress.X86_64
