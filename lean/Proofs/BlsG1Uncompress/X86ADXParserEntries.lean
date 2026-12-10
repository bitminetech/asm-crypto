import Proofs.BlsG1Uncompress.X86ADXParserGrants

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpFromBytes.StandardADXX86_64
open Crypto.BlsFpMul.X86_64 (readLimbs)

/-- Paired ADX setup and parser execution from locally constructed child
    invocations, with successful endpoint values tied to the field reference. -/
theorem paired_adx_parser_entries_accept {base : Val} {s t : Cpu}
    (left right : ADXParserEntry (adxParseAt base))
    (setupS : ADXParentSetup base s left.authority left.invocation)
    (setupT : ADXParentSetup base t right.authority right.invocation)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : SamePublic left.invocation right.invocation)
    (validS : left.invocation.valid) (validT : right.invocation.valid) :
    (∃ events, LinkedReplay (adxParserFamily base) left.authority s events (finished left.invocation.cpu) ∧
      LinkedReplay (adxParserFamily base) right.authority t events (finished right.invocation.cpu)) ∧
    (∀ decoded, Crypto.BlsFpFromBytes.reference left.invocation.bytes = some decoded →
      (readLimbs (finished left.invocation.cpu).mem (outputRegion left.invocation.cpu).base).bytes = decoded) ∧
    (∀ decoded, Crypto.BlsFpFromBytes.reference right.invocation.bytes = some decoded →
      (readLimbs (finished right.invocation.cpu).mem (outputRegion right.invocation.cpu).base).bytes = decoded) ∧
    (finished left.invocation.cpu).regs.get .rax = 0#64 ∧ (finished right.invocation.cpu).regs.get .rax = 0#64 := by
  have authS : left.invocation.authority = parserAuthority left.authority (scope (adxParseAt base) left.invocation.cpu) (adxParserCode (adxParseAt base)) := rfl
  have authT : right.invocation.authority = parserAuthority right.authority (scope (adxParseAt base) right.invocation.cpu) (adxParserCode (adxParseAt base)) := rfl
  refine ⟨paired_adx_parser_accept_parent_setup (base := base) (s := s) (t := t) (left := left.invocation) (right := right.invocation) authS authT setupS setupT stack same validS validT, ?_, ?_, ?_, ?_⟩
  · exact (adx_parser_success_result left.invocation validS).1
  · exact (adx_parser_success_result right.invocation validT).1
  · exact (adx_parser_success_result left.invocation validS).2
  · exact (adx_parser_success_result right.invocation validT).2

/-- Rejection includes the field-reference failure and destination frame for
    each child, while preserving equal observable parser traces. -/
theorem paired_adx_parser_entries_reject {base : Val} {s t : Cpu}
    (left right : ADXParserEntry (adxParseAt base))
    (setupS : ADXParentSetup base s left.authority left.invocation)
    (setupT : ADXParentSetup base t right.authority right.invocation)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (same : SamePublic left.invocation right.invocation)
    (badS : ¬ left.invocation.valid) (badT : ¬ right.invocation.valid) :
    (∃ events, LinkedReplay (adxParserFamily base) left.authority s events (rejection left.invocation.cpu) ∧
      LinkedReplay (adxParserFamily base) right.authority t events (rejection right.invocation.cpu)) ∧
    Crypto.BlsFpFromBytes.reference left.invocation.bytes = none ∧
    Crypto.BlsFpFromBytes.reference right.invocation.bytes = none ∧
    (rejection left.invocation.cpu).regs.get .rax = 10#64 ∧ (rejection right.invocation.cpu).regs.get .rax = 10#64 ∧
    (∀ p, (outputRegion left.invocation.cpu).Contains p → (rejection left.invocation.cpu).mem.read p = left.invocation.cpu.mem.read p) ∧
    (∀ p, (outputRegion right.invocation.cpu).Contains p → (rejection right.invocation.cpu).mem.read p = right.invocation.cpu.mem.read p) := by
  have authS : left.invocation.authority = parserAuthority left.authority (scope (adxParseAt base) left.invocation.cpu) (adxParserCode (adxParseAt base)) := rfl
  have authT : right.invocation.authority = parserAuthority right.authority (scope (adxParseAt base) right.invocation.cpu) (adxParserCode (adxParseAt base)) := rfl
  exact ⟨paired_adx_parser_reject_parent_setup (base := base) (s := s) (t := t) (left := left.invocation) (right := right.invocation) authS authT setupS setupT stack same badS badT,
    (adx_parser_reject_result left.invocation badS).1, (adx_parser_reject_result right.invocation badT).1,
    (adx_parser_reject_result left.invocation badS).2.1, (adx_parser_reject_result right.invocation badT).2.1,
    (adx_parser_reject_result left.invocation badS).2.2, (adx_parser_reject_result right.invocation badT).2.2⟩

end Crypto.BlsG1Uncompress.X86_64
