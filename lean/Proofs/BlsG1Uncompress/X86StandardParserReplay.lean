import Proofs.BlsG1Uncompress.X86StandardParserFamily
import Proofs.BlsG1Neg.X86CopyTrace
import Proofs.BlsFpFromBytes.X86StandardTrace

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

end Crypto.BlsG1Uncompress.X86_64
