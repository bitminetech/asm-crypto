import Proofs.BlsG2Uncompress.RISCVParserFields
import Proofs.BlsG2Uncompress.RISCVParserFixed

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}

inductive Parsing (base : Addr) (s : CPU) : Bool → List (List Access) → CPU → Prop where
  | first {front taken out}
      (prefixRun : Replay base s front (finiteParserEntered base s))
      (parser : ParserStep base true (finiteParserEntered base s) taken out)
      (bound : front.length ≤ 400) : Parsing base s true (front ++ taken) out
  | second {first call last middle out}
      (front : Parsing base s true first middle)
      (setup : Replay base middle call (entered .parseLow base middle))
      (parser : ParserStep base false (entered .parseLow base middle) last out)
      (bound : call.length ≤ 5) : Parsing base s false (first ++ call ++ last) out

def parseLimit : Nat := 405 + 2 * (parserLimit + 1)

theorem Parsing.length (path : Parsing base s high events t) :
    events.length ≤ (if high then 400 + (parserLimit + 1) else parseLimit) := by
  induction path with
  | first _ parser len =>
    rw [List.length_append, if_pos rfl]
    exact Nat.add_le_add len parser.bound
  | second _ _ parser len ih =>
    have n := parser.bound
    simp only [List.length_append, Bool.false_eq_true, if_false, if_true, parseLimit] at ih ⊢
    omega

theorem Parsing.stable (path : Parsing base s high events t) : Stable s t := by
  induction path with
  | first front parser _ => exact front.stable.trans parser.stable
  | second _ setup parser _ ih => exact (ih.trans setup.stable).trans parser.stable

theorem Parsing.anchors (path : Parsing base s high events t) (access : FiniteCopyAccess s) : Anchored s t := by
  induction path with
  | first _ parser _ => exact parser.anchors ((prepared_anchors s access).enter .parseHigh base)
  | second _ _ parser _ ih => exact parser.anchors (ih.enter .parseLow base)

theorem Parsing.fixed (path : Parsing base s high events t) (start : WrapperReady base s) : Fixed s t := by
  induction path with
  | first front parser _ =>
    exact Fixed.trans (front.fixed start.image) (parser.fixed (start.advance front.stable))
  | second front setup parser _ ih =>
    have here := start.advance front.stable
    exact (ih.trans (setup.fixed here.image)).trans (parser.fixed (here.advance setup.stable))

def coefficient (high : Bool) (s : CPU) :=
  Crypto.BlsFpFromBytes.reference ((if high then highBytes else lowBytes) (finiteBytes s))

theorem Parsing.position (path : Parsing base s high events t)
    (access : FiniteCopyAccess s) (space : FiniteParserPlacement base s) :
    t.pc = base + (if (coefficient high s).isSome then
      (if high then 0x148#64 else 0x152#64) else 0x20e#64) := by
  cases path with
  | first _ parser _ =>
    rw [parser.position (high_at base s access), high_input base s access]
    rfl
  | second front setup parser _ =>
    have pos := low_at base (front.anchors access)
    cases front with
    | first _ before _ =>
      rw [parser.position pos, low_input before access space]
      rfl

theorem Parsing.fields {hi lo : FieldElement}
    (path : Parsing base s false events t) (access : FiniteCopyAccess s) (space : FiniteParserPlacement base s)
    (highOk : coefficient true s = some hi) (lowOk : coefficient false s = some lo) :
    (readFp2 t.mem (s.reg 2#5)).bytes = (⟨lo,hi⟩ : Element) ∧ Crypto.BlsG2Neg.ValidCoordinate ⟨lo,hi⟩ := by
  cases path with
  | second front _ parser _ =>
    cases front with
    | first _ before _ => exact parsed_fields before parser access space highOk lowOk

#print axioms Parsing.length
#print axioms Parsing.stable
#print axioms Parsing.anchors
#print axioms Parsing.fixed
#print axioms Parsing.position
#print axioms Parsing.fields

end Crypto.BlsG2Uncompress.RISCV64
