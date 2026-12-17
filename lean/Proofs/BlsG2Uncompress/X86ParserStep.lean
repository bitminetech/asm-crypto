import Proofs.BlsG2Uncompress.X86ParserRoute

set_option maxRecDepth 25000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


theorem parse_paired (left : ParserStart fast base ra a) (right : ParserStart fast base rb b)
    (sp : a.regs.get .rsp = b.regs.get .rsp) (bytes : inputBytes a = inputBytes b)
    (p : ParsingPath fast base ra a ev s) (q : ParsingPath fast base rb b ev t)
    (ea : ParserEntry fast base high a s) (eb : ParserEntry fast base high b t) :
    ∃ x y trail, ParsingPath fast base ra s trail x ∧ ParsingPath fast base rb t trail y ∧
      Parsed base high a s x ∧ Parsed base high b t y ∧ trail.length ≤ 10002 := by
  have la := ea.ready (left.room high) p.preserves (left.link high)
  have lb := eb.ready (right.room high) q.preserves (right.link high)
  obtain ⟨u, v, e, first, second, fa, fb, count⟩ := parser_pair la lb (ea.public eb sp bytes)
  have sa : ParsingPath fast base ra s e u := .parse first
  have sb : ParsingPath fast base rb t e v := .parse second
  obtain ⟨_, xa, xb, da, db, n⟩ := status_paired fast (parseSite high) (base := base) u v
    (fa.pc.trans ea.link) (fb.pc.trans eb.link) fa.live fb.live
    (left.kept (p.append sa)) (right.kept (q.append sb)) left.code right.code left.invalid
  exact ⟨_, _, _, sa.append (.wrapper xa), sb.append (.wrapper xb),
    fa.route ea da, fb.route eb db, by rw [List.length_append, n]; omega⟩

theorem Parsed.pc_ok (h : Parsed base high a s t) {x : FieldElement}
    (ok : coefficient high a = some x) : t.rip = parserLink base high + 9#64 := by
  rw [h.pc, parseNext, ok]; rfl

theorem Parsed.pc_bad (h : Parsed base high a s t)
    (bad : coefficient high a = none) : t.rip = base + 0x5c3#64 := by
  rw [h.pc, parseNext, bad]; rfl

theorem Parsed.link (h : Parsed base high a s t) (access : LinkAccess ra a) : LinkAccess ra t := by
  unfold LinkAccess
  rw [h.stack]
  exact access

theorem ParserEntry.low (h : Parsed base true a s t) (e : Entered fast base .parseLow t u)
    (bytes : (readWords (byteView t.mem) (t.regs.get .rsp + 336#64)).bytes = lowBytes (inputBytes a)) :
    ParserEntry fast base false a u := by
  refine ⟨?_, e.live, by rw [e.stack, h.stack], ?_, ?_, e.link, e.input.trans h.input,
    e.output.trans h.output, e.header.trans h.header, ?_⟩
  · cases fast <;> exact e.pc
  · exact e.first.trans (congrArg (· + 336#64) h.stack)
  · rw [if_neg (by decide), BitVec.add_zero]; exact e.second.trans h.stack
  · rw [parserBytes, native_limbs]; exact e.low bytes

#print axioms parse_paired
#print axioms Parsed.pc_ok
#print axioms Parsed.pc_bad
#print axioms Parsed.link
#print axioms ParserEntry.low

end Crypto.BlsG2Uncompress.X86_64
