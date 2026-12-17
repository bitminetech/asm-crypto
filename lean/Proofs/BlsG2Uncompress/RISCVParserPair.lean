import Proofs.BlsG2Uncompress.RISCVParserResult
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_mem restricted_read64 poly_restore_replay)
open Crypto.BlsG1Uncompress.RISCV64 (StandardParserCaller parserChild parserChild_seen
  parser_accept_return parser_accept_saved parser_accept_output parser_accept_bound
  parser_reject_return standard_parser_accept_restore poly_replay_length)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpFromBytes.StandardRISCV64
open Crypto.BlsFpCanonical.RISCV64 (savedReg)

variable {atPC : Addr} {s t out : CPU}

theorem parser_paired (left : StandardParserCaller atPC s) (right : StandardParserCaller atPC t)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5)
    (output : s.reg 11#5 = t.reg 11#5) (ra : s.reg 1#5 = t.reg 1#5)
    (bytes : parserInput s = parserInput t) :
    ∃ events a b, events.length ≤ parserLimit ∧ ParserRun atPC s events a ∧
      ParserRun atPC t events b ∧ Parsed s a ∧ Parsed t b := by
  let ca := parserChild left
  let cb := parserChild right
  have validity : ca.valid ↔ cb.valid := by rw [valid_input left, valid_input right, bytes]
  have same : SamePublic ca cb := by
    refine ⟨?_, ?_, ?_, ?_, validity⟩
    all_goals simp only [ca, cb, parserChild, inputRegion, outputRegion, view_register, stack, input, output, ra]
  by_cases good : ca.valid
  · have also := validity.mp good
    have readyA := call_ready ca good
    have readyB := call_ready cb also
    obtain ⟨wa, ma⟩ := readyA.native_mul
    obtain ⟨wb, mb⟩ := readyB.native_mul
    obtain ⟨a, b, d, pathA⟩ := accept_replay ca good readyA wa ma
    obtain ⟨x, y, z, pathB⟩ := accept_replay cb also readyB wb mb
    have eq := public_accept same good also pathA pathB
    obtain ⟨_, _, sa, p1, p2, p3, seenS, frameS⟩ := standard_parser_accept_restore ca pathA (parserChild_seen left)
    obtain ⟨_, _, sb, q1, q2, q3, seenT, frameT⟩ := standard_parser_accept_restore cb pathB (parserChild_seen right)
    have pa := ParserRun.accept p1 p2 p3
    have pb := ParserRun.accept q1 q2 q3
    rw [← eq] at pb
    exact ⟨_, sa, sb, pa.bound, pa, pb, parser_success left good seenS frameS,
      parser_success right also seenT frameT⟩
  · have bad := mt validity.mpr good
    obtain ⟨a, pathA⟩ := reject_replay ca good
    obtain ⟨b, pathB⟩ := reject_replay cb bad
    have eq := public_reject same good bad pathA pathB
    obtain ⟨sa, p, seenS, frameS⟩ := poly_restore_replay pathA s (parserChild_seen left)
    obtain ⟨sb, q, seenT, frameT⟩ := poly_restore_replay pathB t (parserChild_seen right)
    rw [← eq] at q
    exact ⟨_, sa, sb, (ParserRun.reject p).bound, .reject p, .reject q,
      parser_failure left good seenS frameS, parser_failure right bad seenT frameT⟩

#print axioms parser_paired

end Crypto.BlsG2Uncompress.RISCV64
