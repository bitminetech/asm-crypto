import Proofs.BlsG2Uncompress.RISCVParserStep
import Proofs.BlsG2Uncompress.PointMemory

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

open Crypto.BlsFpFromBytes.StandardRISCV64 (stackRegion outputRegion stack_sub)
open Crypto.Baseline (Region)

def finiteBytes (s : CPU) := readMemoryBytes s.mem (s.reg 9#5)

theorem ParserStep.untouched (path : ParserStep base high a events u)
    (atEntry : ParserAt base s a high) (space : FiniteParserPlacement base s)
    (off : Nat) (fits : off + 48 ≤ 384) (after : parserDestination high + 48 ≤ off) :
    readWords u.mem (s.reg 2#5 + BitVec.ofNat 64 off) =
      readWords a.mem (s.reg 2#5 + BitVec.ofNat 64 off) := by
  have room := space.room
  have upper := space.upper
  have plus (n : Nat) (ok : n < 384) :
      (s.reg 2#5 + BitVec.ofNat 64 n).toNat = (s.reg 2#5).toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega)]
  have delta := plus off (by omega)
  have dest := plus (parserDestination high) (by omega)
  have below := stack_sub 240 room
  apply Crypto.BlsFp12Conjugate.words_agree
  · change (s.reg 2#5 + BitVec.ofNat 64 off).toNat + 48 ≤ 2^64
    omega
  · intro p within
    have start : (s.reg 2#5 + BitVec.ofNat 64 off).toNat ≤ p.toNat := within.1
    apply path.outside
    · simp only [outputRegion, Region.Contains, atEntry.dest, dest]
      omega
    · simp only [stackRegion, Region.Contains, atEntry.stack, below]
      omega

theorem ParserStep.field (path : ParserStep base high a events u)
    (pos : ParserAt base s a high) {x : FieldElement}
    (good : Crypto.BlsFpFromBytes.reference (parserInput a) = some x) :
    (readWords u.mem (s.reg 2#5 + BitVec.ofNat 64 (parserDestination high))).bytes = x ∧
      Crypto.BlsFpNeg.Valid x := by
  obtain ⟨eq, bound⟩ := path.value good
  rw [pos.dest] at eq
  refine ⟨eq, ?_⟩
  rw [Crypto.BlsFpNeg.Valid, ← eq, Crypto.BlsFpNeg.ofLE_words]
  rw [pos.dest] at bound
  exact bound

theorem high_input (base : Addr) (s : CPU) (access : FiniteCopyAccess s) :
    parserInput (finiteParserEntered base s) = highBytes (finiteBytes s) :=
  (finite_parser_encoding base s access).1

theorem low_input (path : ParserStep base true (finiteParserEntered base s) events u)
    (access : FiniteCopyAccess s) (space : FiniteParserPlacement base s) :
    parserInput (entered .parseLow base u) = lowBytes (finiteBytes s) := by
  have entry := high_at base s access
  have anchors := path.anchors ((prepared_anchors s access).enter .parseHigh base)
  have kept := path.untouched entry space 336 (by decide) (by decide)
  have regs := low_at base anchors
  change (readWords (entered .parseLow base u).mem ((entered .parseLow base u).reg 10#5)).bytes = _
  rw [(entered_effect .parseLow base u).memory, regs.source]
  exact (congrArg (·.bytes) kept).trans (finite_parser_encoding base s access).2

theorem parsed_fields {ev : List (List Access)} {hi lo : FieldElement}
    (first : ParserStep base true (finiteParserEntered base s) events u)
    (second : ParserStep base false (entered .parseLow base u) ev v)
    (access : FiniteCopyAccess s) (space : FiniteParserPlacement base s)
    (highOk : Crypto.BlsFpFromBytes.reference (highBytes (finiteBytes s)) = some hi)
    (lowOk : Crypto.BlsFpFromBytes.reference (lowBytes (finiteBytes s)) = some lo) :
    (readFp2 v.mem (s.reg 2#5)).bytes = (⟨lo,hi⟩ : Element) ∧
      Crypto.BlsG2Neg.ValidCoordinate ⟨lo,hi⟩ := by
  have pos := low_at base (first.anchors ((prepared_anchors s access).enter .parseHigh base))
  obtain ⟨x, vx⟩ := first.field (high_at base s access) (by rw [high_input base s access]; exact highOk : Crypto.BlsFpFromBytes.reference _ = some hi)
  obtain ⟨y, vy⟩ := second.field pos (by rw [low_input first access space]; exact lowOk : Crypto.BlsFpFromBytes.reference _ = some lo)
  have z := second.untouched pos space 48 (by decide) (by decide)
  rw [(entered_effect .parseLow base u).memory] at z
  change (readWords v.mem (s.reg 2#5 + 0#64)).bytes = lo at y
  rw [BitVec.add_zero] at y
  have high : (readWords v.mem (s.reg 2#5 + 48#64)).bytes = hi := (congrArg (·.bytes) z).trans x
  exact ⟨congrArg₂ Element.mk y high, vy, vx⟩

#print axioms ParserStep.untouched
#print axioms ParserStep.field
#print axioms high_input
#print axioms low_input
#print axioms parsed_fields

end Crypto.BlsG2Uncompress.RISCV64
