import Proofs.BlsG1Uncompress.X86StandardParserEntry
import Proofs.BlsG1Uncompress.X86StandardParserResult
import Proofs.BlsG1Uncompress.X86StandardMultiply

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpFromBytes.StandardX86_64

theorem paired_standard_parser_reject {base : Val} {s t : Cpu} {front : List Event}
    (left right : StandardParserEntry (standardParseAt base))
    (prefixS : LinkedReplay (wrapperFamily base) left.authority s front left.cpu)
    (prefixT : LinkedReplay (wrapperFamily base) right.authority t front right.cpu)
    (same : SamePublic left.invocation right.invocation)
    (caseS : ¬ left.invocation.valid) (caseT : ¬ right.invocation.valid) :
    ∃ events, LinkedReplay (standardParserFamily base) left.authority s events (rejection left.cpu) ∧
      LinkedReplay (standardParserFamily base) right.authority t events (rejection right.cpu) := by
  obtain ⟨a, b, runS⟩ := reject_path left.invocation caseS
  obtain ⟨c, d, runT⟩ := reject_path right.invocation caseT
  have matching := public_reject same caseS caseT runS runT
  have childS := child_standard_parser_family (base := base) runS.linked
  have childT := child_standard_parser_family (base := base) runT.linked
  rw [← matching] at childT
  have outerS := standard_parser_replay_outer (scope := scope (standardParseAt base) left.cpu)
    (code := standardParserCode (standardParseAt base)) childS
  have outerT := standard_parser_replay_outer (scope := scope (standardParseAt base) right.cpu)
    (code := standardParserCode (standardParseAt base)) childT
  exact ⟨front ++ (a ++ b), (wrapper_standard_parser_family prefixS).append outerS,
    (wrapper_standard_parser_family prefixT).append outerT⟩

theorem paired_standard_parser_accept {base : Val} {s t : Cpu} {front : List Event}
    (left right : StandardParserEntry (standardParseAt base))
    (prefixS : LinkedReplay (wrapperFamily base) left.authority s front left.cpu)
    (prefixT : LinkedReplay (wrapperFamily base) right.authority t front right.cpu)
    (same : SamePublic left.invocation right.invocation)
    (caseS : left.invocation.valid) (caseT : right.invocation.valid) :
    ∃ events, LinkedReplay (standardParserFamily base) left.authority s events (finished left.cpu) ∧
      LinkedReplay (standardParserFamily base) right.authority t events (finished right.cpu) := by
  obtain ⟨a, b, c, d, runS⟩ := accept_path left.invocation caseS (call_ready left.invocation caseS)
  obtain ⟨e, f, g, h, runT⟩ := accept_path right.invocation caseT (call_ready right.invocation caseT)
  have matching := public_accept same caseS caseT runS runT
  have childS := child_standard_parser_family (base := base) runS.linked
  have childT := child_standard_parser_family (base := base) runT.linked
  rw [← matching] at childT
  have outerS := standard_parser_replay_outer (scope := scope (standardParseAt base) left.cpu)
    (code := standardParserCode (standardParseAt base)) childS
  have outerT := standard_parser_replay_outer (scope := scope (standardParseAt base) right.cpu)
    (code := standardParserCode (standardParseAt base)) childT
  exact ⟨front ++ (a ++ b ++ edgeEvents left.cpu ++ c ++ d), (wrapper_standard_parser_family prefixS).append outerS,
    (wrapper_standard_parser_family prefixT).append outerT⟩

end Crypto.BlsG1Uncompress.X86_64
