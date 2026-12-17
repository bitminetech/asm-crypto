import Proofs.BlsG2Uncompress.X86ParserExit
import Proofs.BlsG2Uncompress.FieldValues

set_option maxRecDepth 25000
set_option maxHeartbeats 720000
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


def RejectedParsers (fast : Bool) (base : Val) (ra rb : Authority) (a b : Cpu) : Prop :=
  ∃ trail x y, ParsingPath fast base ra a trail x ∧ ParsingPath fast base rb b trail y ∧
    trail.length ≤ 20076 ∧ Failed a x ∧ Failed b y

theorem reject_parsers (pair : HeaderPair fast base ra rb a b)
    (left : ParseInputs fast base ra a) (right : ParseInputs fast base rb b)
    (roomA : ReturnRoom ra a) (roomB : ReturnRoom rb b) (head : FiniteHeader a)
    (p : ParsingPath fast base ra a ev s) (q : ParsingPath fast base rb b ev t)
    (n : ev.length ≤ 20067) (fa : Parsed base high a u s) (fb : Parsed base high b v t)
    (bad : coefficient high a = none) : RejectedParsers fast base ra rb a b := by
  have same : coefficient high b = none := by rw [coefficient, ← pair.data]; exact bad
  obtain ⟨_, lastA, lastB, size, x, y⟩ := reject_finite pair (fa.reject bad) (fb.reject same)
    (left.kept p) (right.kept q) (roomA.advance p.preserves fa.stack) (roomB.advance q.preserves fb.stack)
    (head.failure bad)
  exact ⟨_, _, _, p.append (.wrapper lastA), q.append (.wrapper lastB),
    by rw [List.length_append, size]; omega, x, y⟩

theorem malformed_paired (pair : HeaderPair fast base ra rb a b)
    (left : ParseInputs fast base ra a) (right : ParseInputs fast base rb b)
    (roomA : ReturnRoom ra a) (roomB : ReturnRoom rb b) (head : FiniteHeader a)
    (same : a.regs.get .rbx = b.regs.get .rbx)
    (failed : coefficient true a = none ∨ coefficient false a = none) :
    RejectedParsers fast base ra rb a b := by
  obtain ⟨_, _, _, ha, hb, n⟩ := high_paired pair left right same head.compressed head.ordinary
  cases highResult : coefficient true a with
  | none =>
    obtain ⟨_, _, fa⟩ := ha.result
    obtain ⟨_, _, fb⟩ := hb.result
    exact reject_parsers pair left right roomA roomB head ha.path hb.path
      (n.trans (by decide)) fa fb highResult
  | some hi =>
    have bad := failed.resolve_left (by rw [highResult]; simp)
    obtain ⟨_, _, _, p, q, x, y, m⟩ := low_paired pair left right ha hb highResult
    obtain ⟨_, fa, _⟩ := x.result
    obtain ⟨_, fb, _⟩ := y.result
    exact reject_parsers pair left right roomA roomB head p q (by omega) fa fb bad

theorem parsed_paired (pair : HeaderPair fast base ra rb a b)
    (left : ParseInputs fast base ra a) (right : ParseInputs fast base rb b)
    (head : FiniteHeader a) (same : a.regs.get .rbx = b.regs.get .rbx) {hi lo : FieldElement}
    (highOk : coefficient true a = some hi) (lowOk : coefficient false a = some lo) :
    ∃ trail x y, ParsingPath fast base ra a trail x ∧ ParsingPath fast base rb b trail y ∧
      trail.length ≤ 20067 ∧ SquareInput base a x ⟨lo,hi⟩ ∧ SquareInput base b y ⟨lo,hi⟩ ∧
      Crypto.BlsG2Neg.ValidCoordinate ⟨lo,hi⟩ := by
  obtain ⟨_, _, _, ha, hb, n⟩ := high_paired pair left right same head.compressed head.ordinary
  obtain ⟨_, _, _, p, q, x, y, m⟩ := low_paired pair left right ha hb highOk
  have also : coefficient false b = some lo := by rw [coefficient, ← pair.data]; exact lowOk
  exact ⟨_, _, _, p, q, by omega, x.success left.bounds lowOk, y.success right.bounds also,
    parsed_valid lowOk, parsed_valid highOk⟩

#print axioms reject_parsers
#print axioms malformed_paired
#print axioms parsed_paired

end Crypto.BlsG2Uncompress.X86_64
