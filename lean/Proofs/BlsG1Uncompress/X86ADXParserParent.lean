import Proofs.BlsG1Uncompress.X86ADXParserAuthority

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpFromBytes.StandardADXX86_64

/-- Join wrapper instructions authorized by the caller with a child parser
    replay authorized by a restriction of that same caller authority. -/
theorem paired_adx_parser_reject_parent {base : Val} {s t : Cpu}
    {left right : Invocation (adxParseAt base)} {outerS outerT : Authority}
    {scopeS scopeT : BorrowScope} {codeS codeT : Val → Prop} {front : List Event}
    (authorityS : left.authority = parserAuthority outerS scopeS codeS)
    (authorityT : right.authority = parserAuthority outerT scopeT codeT)
    (prefixS : LinkedReplay (adxWrapperFamily base) outerS s front left.cpu)
    (prefixT : LinkedReplay (adxWrapperFamily base) outerT t front right.cpu)
    (same : SamePublic left right) (badS : ¬ left.valid) (badT : ¬ right.valid) :
    ∃ events, LinkedReplay (adxParserFamily base) outerS s events (rejection left.cpu) ∧
      LinkedReplay (adxParserFamily base) outerT t events (rejection right.cpu) := by
  obtain ⟨a, b, runS⟩ := reject_path left badS
  obtain ⟨c, d, runT⟩ := reject_path right badT
  have matching := public_reject same badS badT runS runT
  have childS := child_adx_parser_family runS.linked
  have childT := child_adx_parser_family runT.linked
  rw [authorityS] at childS
  rw [authorityT, ← matching] at childT
  exact ⟨front ++ (a ++ b), (wrapper_adx_parser_family prefixS).append (parser_replay_outer childS),
    (wrapper_adx_parser_family prefixT).append (parser_replay_outer childT)⟩

theorem paired_adx_parser_accept_parent {base : Val} {s t : Cpu}
    {left right : Invocation (adxParseAt base)} {outerS outerT : Authority}
    {scopeS scopeT : BorrowScope} {codeS codeT : Val → Prop} {front : List Event}
    (authorityS : left.authority = parserAuthority outerS scopeS codeS)
    (authorityT : right.authority = parserAuthority outerT scopeT codeT)
    (prefixS : LinkedReplay (adxWrapperFamily base) outerS s front left.cpu)
    (prefixT : LinkedReplay (adxWrapperFamily base) outerT t front right.cpu)
    (same : SamePublic left right) (validS : left.valid) (validT : right.valid) :
    ∃ events, LinkedReplay (adxParserFamily base) outerS s events (finished left.cpu) ∧
      LinkedReplay (adxParserFamily base) outerT t events (finished right.cpu) := by
  have readyS := call_ready left validS
  have readyT := call_ready right validT
  obtain ⟨a, b, c, d, runS⟩ := accept_path left validS readyS
  obtain ⟨e, f, g, h, runT⟩ := accept_path right validT readyT
  have matching := public_accept same validS validT runS runT
  have childS := child_adx_parser_family runS.linked
  have childT := child_adx_parser_family runT.linked
  rw [authorityS] at childS
  rw [authorityT, ← matching] at childT
  exact ⟨front ++ (a ++ b ++ edgeEvents left.cpu ++ c ++ d),
    (wrapper_adx_parser_family prefixS).append (parser_replay_outer childS),
    (wrapper_adx_parser_family prefixT).append (parser_replay_outer childT)⟩

/-- The actual wrapper setup is checked against the outer authority. -/
structure ADXParentSetup (base : Val) (s : Cpu) (outer : Authority)
    (child : Invocation (adxParseAt base)) : Prop where
  pc : s.rip = base + 0x17e#64
  image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s
  live : s.ms = none
  first : Crypto.HMACSHA256.X86_64.PermittedAccesses outer s adxParserFirst []
  second : Crypto.HMACSHA256.X86_64.PermittedAccesses outer (step adxParserFirst s) adxParserSecond []
  call : Crypto.HMACSHA256.X86_64.PermittedAccesses outer (step adxParserSecond (step adxParserFirst s)) adxParserCall
    [⟨true, (step adxParserSecond (step adxParserFirst s)).regs.get .rsp - 8#64, 8⟩]
  entry : child.cpu = step adxParserCall (step adxParserSecond (step adxParserFirst s))

theorem paired_adx_parser_reject_parent_setup {base : Val} {s t : Cpu}
    {left right : Invocation (adxParseAt base)} {outerS outerT : Authority}
    {scopeS scopeT : BorrowScope} {codeS codeT : Val → Prop}
    (authorityS : left.authority = parserAuthority outerS scopeS codeS)
    (authorityT : right.authority = parserAuthority outerT scopeT codeT)
    (setupS : ADXParentSetup base s outerS left) (setupT : ADXParentSetup base t outerT right)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : SamePublic left right) (badS : ¬ left.valid) (badT : ¬ right.valid) :
    ∃ events, LinkedReplay (adxParserFamily base) outerS s events (rejection left.cpu) ∧
      LinkedReplay (adxParserFamily base) outerT t events (rejection right.cpu) := by
  obtain ⟨_, runS, runT, _⟩ := adx_parser_setup_call_paired s t setupS.pc setupT.pc stack setupS.image setupT.image
    setupS.live setupT.live setupS.first setupT.first setupS.second setupT.second setupS.call setupT.call
  rw [← setupS.entry] at runS
  rw [← setupT.entry] at runT
  exact paired_adx_parser_reject_parent authorityS authorityT runS runT same badS badT

theorem paired_adx_parser_accept_parent_setup {base : Val} {s t : Cpu}
    {left right : Invocation (adxParseAt base)} {outerS outerT : Authority}
    {scopeS scopeT : BorrowScope} {codeS codeT : Val → Prop}
    (authorityS : left.authority = parserAuthority outerS scopeS codeS)
    (authorityT : right.authority = parserAuthority outerT scopeT codeT)
    (setupS : ADXParentSetup base s outerS left) (setupT : ADXParentSetup base t outerT right)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : SamePublic left right) (validS : left.valid) (validT : right.valid) :
    ∃ events, LinkedReplay (adxParserFamily base) outerS s events (finished left.cpu) ∧
      LinkedReplay (adxParserFamily base) outerT t events (finished right.cpu) := by
  obtain ⟨_, runS, runT, _⟩ := adx_parser_setup_call_paired s t setupS.pc setupT.pc stack setupS.image setupT.image
    setupS.live setupT.live setupS.first setupT.first setupS.second setupT.second setupS.call setupT.call
  rw [← setupS.entry] at runS
  rw [← setupT.entry] at runT
  exact paired_adx_parser_accept_parent authorityS authorityT runS runT same validS validT

end Crypto.BlsG1Uncompress.X86_64
