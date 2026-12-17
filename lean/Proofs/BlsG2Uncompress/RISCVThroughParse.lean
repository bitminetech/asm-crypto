import Proofs.BlsG2Uncompress.RISCVParserPaths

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

structure ParseStart (base : Addr) (s : CPU) where
  pc : s.pc = base + 0x118#64
  ready : WrapperReady base s
  access : FiniteCopyAccess s
  space : FiniteParserPlacement base s

structure ParsePublic (s t : CPU) : Prop where
  flow : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t
  bytes : finiteBytes s = finiteBytes t

theorem ParsePublic.coefficients (same : ParsePublic s t) (high : Bool) :
    coefficient high s = coefficient high t := by
  rw [coefficient, coefficient, same.bytes]

theorem high_pair (left : ParseStart base s) (right : ParseStart base t) (same : ParsePublic s t) :
    ∃ events u v, Parsing base s true events u ∧ Parsing base t true events v := by
  obtain ⟨_, n, a, b⟩ := finite_parser_paired s t left.pc right.pc left.ready.image right.ready.image
    left.ready.grants right.ready.grants same.flow left.access right.access
  have ea : ParserEntry base true s (finiteParserEntered base s) :=
    ⟨high_at base s left.access, a.stable, (prepared_anchors s left.access).enter .parseHigh base⟩
  have eb : ParserEntry base true t (finiteParserEntered base t) :=
    ⟨high_at base t right.access, b.stable, (prepared_anchors t right.access).enter .parseHigh base⟩
  obtain ⟨_, u, v, p, q⟩ := parser_step_paired ea eb left.space right.space left.ready right.ready same.flow
    (by rw [high_input base s left.access, high_input base t right.access, same.bytes])
  exact ⟨_, u, v, .first a p n, .first b q n⟩

theorem Parsing.low_bytes (path : Parsing base s true events u) (initial : ParseStart base s) :
    parserInput (entered .parseLow base u) = lowBytes (finiteBytes s) := by
  cases path with
  | first _ parser _ => exact low_input parser initial.access initial.space

theorem low_pair (left : ParseStart base s) (right : ParseStart base t) (same : ParsePublic s t)
    {hi : FieldElement} (good : coefficient true s = some hi) :
    ∃ events u v, Parsing base s false events u ∧ Parsing base t false events v := by
  obtain ⟨_, a, b, pa, pb⟩ := high_pair left right same
  have posa : a.pc = base + 0x148#64 := by rw [pa.position left.access left.space, good]; rfl
  have posb : b.pc = base + 0x148#64 := by
    rw [pb.position right.access right.space, ← same.coefficients true, good]; rfl
  have aReady := left.ready.advance pa.stable
  have bReady := right.ready.advance pb.stable
  obtain ⟨_, n, x, y⟩ := invoke_paired .parseLow a b posa posb aReady.image bReady.image aReady.grants bReady.grants
  have sa := pa.anchors left.access
  have sb := pb.anchors right.access
  have ea : ParserEntry base false s (entered .parseLow base a) :=
    ⟨low_at base sa, pa.stable.trans x.stable, sa.enter .parseLow base⟩
  have eb : ParserEntry base false t (entered .parseLow base b) :=
    ⟨low_at base sb, pb.stable.trans y.stable, sb.enter .parseLow base⟩
  obtain ⟨_, u, v, p, q⟩ := parser_step_paired ea eb left.space right.space left.ready right.ready same.flow
    (by rw [pa.low_bytes left, pb.low_bytes right, same.bytes])
  exact ⟨_, u, v, .second pa x p n, .second pb y q n⟩

structure SquareInput (base : Addr) (s t : CPU) (x : Element) : Prop where
  pc : t.pc = base + 0x152#64
  ready : WrapperReady base t
  anchors : Anchored s t
  stable : Stable s t
  fixed : Fixed s t
  value : (readFp2 t.mem (s.reg 2#5)).bytes = x
  valid : Crypto.BlsG2Neg.ValidCoordinate x

theorem Parsing.square (path : Parsing base s false events t) (initial : ParseStart base s)
    {hi lo : FieldElement} (highOk : coefficient true s = some hi) (lowOk : coefficient false s = some lo) :
    SquareInput base s t ⟨lo,hi⟩ := by
  have data := path.fields initial.access initial.space highOk lowOk
  refine ⟨?_, initial.ready.advance path.stable, path.anchors initial.access, path.stable,
    path.fixed initial.ready, data.1, data.2⟩
  rw [path.position initial.access initial.space, lowOk]
  rfl

theorem paired_square_input (left : ParseStart base s) (right : ParseStart base t)
    (same : ParsePublic s t) {hi lo : FieldElement}
    (highOk : coefficient true s = some hi) (lowOk : coefficient false s = some lo) :
    ∃ events u v, events.length ≤ parseLimit ∧ Parsing base s false events u ∧ Parsing base t false events v ∧
      SquareInput base s u ⟨lo,hi⟩ ∧ SquareInput base t v ⟨lo,hi⟩ := by
  obtain ⟨_, u, v, a, b⟩ := low_pair left right same highOk
  exact ⟨_, u, v, a.length, a, b, a.square left highOk lowOk,
    b.square right ((same.coefficients true).symm.trans highOk) ((same.coefficients false).symm.trans lowOk)⟩

#print axioms ParsePublic.coefficients
#print axioms high_pair
#print axioms Parsing.low_bytes
#print axioms low_pair
#print axioms Parsing.square
#print axioms paired_square_input

end Crypto.BlsG2Uncompress.RISCV64
