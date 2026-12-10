import Proofs.BlsG1Uncompress.X86ADXParserResult

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpFromBytes.StandardADXX86_64
open Crypto.BlsFpMul.X86_64 (readLimbs)

/-- Paired ADX caller setup and successful parser execution, with the result
    connected to the field decoder reference on each execution. -/
theorem paired_adx_parser_accept_verified {base : Val} {s t : Cpu}
    {left right : Invocation (adxParseAt base)}
    (setupS : ADXParserSetup base s left) (setupT : ADXParserSetup base t right)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : SamePublic left right) (validS : left.valid) (validT : right.valid) :
    (∃ events, LinkedReplay (adxParserFamily base) left.authority s events (finished left.cpu) ∧
      LinkedReplay (adxParserFamily base) right.authority t events (finished right.cpu)) ∧
    (∀ decoded, Crypto.BlsFpFromBytes.reference left.bytes = some decoded →
      (readLimbs (finished left.cpu).mem (outputRegion left.cpu).base).bytes = decoded) ∧
    (∀ decoded, Crypto.BlsFpFromBytes.reference right.bytes = some decoded →
      (readLimbs (finished right.cpu).mem (outputRegion right.cpu).base).bytes = decoded) ∧
    (finished left.cpu).regs.get .rax = 0#64 ∧ (finished right.cpu).regs.get .rax = 0#64 := by
  exact ⟨paired_adx_parser_accept_from_setup setupS setupT stack same validS validT,
    (adx_parser_success_result left validS).1, (adx_parser_success_result right validT).1,
    (adx_parser_success_result left validS).2, (adx_parser_success_result right validT).2⟩

/-- Paired ADX parser rejection, reference failure, and child destination frames. -/
theorem paired_adx_parser_reject_verified {base : Val} {s t : Cpu}
    {left right : Invocation (adxParseAt base)}
    (setupS : ADXParserSetup base s left) (setupT : ADXParserSetup base t right)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : SamePublic left right) (badS : ¬ left.valid) (badT : ¬ right.valid) :
    (∃ events, LinkedReplay (adxParserFamily base) left.authority s events (rejection left.cpu) ∧
      LinkedReplay (adxParserFamily base) right.authority t events (rejection right.cpu)) ∧
    Crypto.BlsFpFromBytes.reference left.bytes = none ∧
    Crypto.BlsFpFromBytes.reference right.bytes = none ∧
    (rejection left.cpu).regs.get .rax = 10#64 ∧ (rejection right.cpu).regs.get .rax = 10#64 ∧
    (∀ p, (outputRegion left.cpu).Contains p → (rejection left.cpu).mem.read p = left.cpu.mem.read p) ∧
    (∀ p, (outputRegion right.cpu).Contains p → (rejection right.cpu).mem.read p = right.cpu.mem.read p) := by
  exact ⟨paired_adx_parser_reject_from_setup setupS setupT stack same badS badT,
    (adx_parser_reject_result left badS).1, (adx_parser_reject_result right badT).1,
    (adx_parser_reject_result left badS).2.1, (adx_parser_reject_result right badT).2.1,
    (adx_parser_reject_result left badS).2.2, (adx_parser_reject_result right badT).2.2⟩

end Crypto.BlsG1Uncompress.X86_64
