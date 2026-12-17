import Proofs.BlsG2Uncompress.RISCVParserRejectPair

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

structure FiniteStart (base : Addr) (s : CPU) where
  pc : s.pc = base
  memory : CallerMemory s
  ready : WrapperReady base s
  space : FiniteParserPlacement base (finiteEntry s)

structure PairedInput (s t : CPU) : Prop where
  flow : PublicFlow [0#5, 2#5, 10#5, 11#5] s t
  bytes : callerBytes s = callerBytes t

theorem finite_start (a : FiniteStart base s) (b : FiniteStart base t)
    (same : PairedInput s t) (compressed : (callerBytes s)[0] &&& 0x80 ≠ 0)
    (ordinary : (callerBytes s)[0] &&& 0x40 = 0) :
    ∃ ev, ev.length ≤ 400 ∧ Replay base s ev (finiteEntry s) ∧ Replay base t ev (finiteEntry t) ∧
      Nonempty (FiniteCaller base s) ∧ Nonempty (FiniteCaller base t) ∧
      ParsePublic (finiteEntry s) (finiteEntry t) := by
  have bit7 := (wire_compressed (s.mem.read8 (s.reg 10#5))).mpr (by rw [← caller_header]; exact compressed)
  have bit6 := (wire_finite (s.mem.read8 (s.reg 10#5))).mpr (by rw [← caller_header]; exact ordinary)
  obtain ⟨ev, n, x, y, pcS, pcT, flow⟩ :=
    finite_entry_dispatch_paired s t a.pc b.pc same.flow (caller_header_eq same.bytes)
      bit7 bit6 a.ready.image b.ready.image a.ready.grants b.ready.grants
      (caller_entry_access a.memory) (caller_entry_access b.memory)
  have left : ParseStart base (finiteEntry s) :=
    ⟨pcS, a.ready.advance x.stable, caller_finite_copy a.memory, a.space⟩
  have right : ParseStart base (finiteEntry t) :=
    ⟨pcT, b.ready.advance y.stable, caller_finite_copy b.memory, b.space⟩
  refine ⟨ev, n, x, y, ⟨⟨a.memory, left, compressed, ordinary⟩⟩,
    ⟨⟨b.memory, right, ?_, ?_⟩⟩, flow, ?_⟩
  · rw [← same.bytes]; exact compressed
  · rw [← same.bytes]; exact ordinary
  · rw [finite_input a.memory, finite_input b.memory, same.bytes]

inductive FromStart (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | rejected {prefixEvents body out} (entry : Replay base s prefixEvents (finiteEntry s))
      (failure : FailedParse base s body out) : FromStart base s (prefixEvents ++ body) out
  | parsed {prefixEvents body out} (entry : Replay base s prefixEvents (finiteEntry s))
      (complete : Parsing base (finiteEntry s) false body out) : FromStart base s (prefixEvents ++ body) out

theorem malformed_paired (a : FiniteStart base s) (b : FiniteStart base t)
    (same : PairedInput s t) (compressed : (callerBytes s)[0] &&& 0x80 ≠ 0)
    (ordinary : (callerBytes s)[0] &&& 0x40 = 0)
    (bad : Crypto.BlsFpFromBytes.reference (highBytes (callerBytes s)) = none ∨
      Crypto.BlsFpFromBytes.reference (lowBytes (callerBytes s)) = none) :
    ∃ ev u v, ev.length ≤ 400 + (parseLimit + 100) ∧ FromStart base s ev u ∧ FromStart base t ev v ∧
      RejectedEncoding s u ∧ RejectedEncoding t v := by
  obtain ⟨_, short, x, y, ⟨left⟩, ⟨right⟩, common⟩ := finite_start a b same compressed ordinary
  have failed : coefficient true (finiteEntry s) = none ∨ coefficient false (finiteEntry s) = none := by
    rw [coefficient, coefficient, finite_input a.memory]
    exact bad
  obtain ⟨_, u, v, n, p, q, resA, resB⟩ := failed_parse_paired left right common failed
  exact ⟨_, u, v, by rw [List.length_append]; exact Nat.add_le_add short n,
    .rejected x p, .rejected y q, resA.at_entry a.memory a.ready.image x,
    resB.at_entry b.memory b.ready.image y⟩

theorem parsed_paired (a : FiniteStart base s) (b : FiniteStart base t)
    (same : PairedInput s t) (compressed : (callerBytes s)[0] &&& 0x80 ≠ 0)
    (ordinary : (callerBytes s)[0] &&& 0x40 = 0) {hi lo : FieldElement}
    (first : Crypto.BlsFpFromBytes.reference (highBytes (callerBytes s)) = some hi)
    (last : Crypto.BlsFpFromBytes.reference (lowBytes (callerBytes s)) = some lo) :
    ∃ ev u v, ev.length ≤ 400 + parseLimit ∧ FromStart base s ev u ∧ FromStart base t ev v ∧
      SquareInput base (finiteEntry s) u ⟨lo,hi⟩ ∧ SquareInput base (finiteEntry t) v ⟨lo,hi⟩ ∧
      Fixed s u ∧ Fixed t v := by
  obtain ⟨_, short, x, y, ⟨left⟩, ⟨right⟩, common⟩ := finite_start a b same compressed ordinary
  obtain ⟨_, u, v, n, p, q, dataS, dataT⟩ :=
    paired_square_input left.initial right.initial common (hi := hi) (lo := lo)
      (by rw [coefficient, finite_input a.memory]; exact first)
      (by rw [coefficient, finite_input a.memory]; exact last)
  exact ⟨_, u, v, by rw [List.length_append]; exact Nat.add_le_add short n,
    .parsed x p, .parsed y q, dataS, dataT, Fixed.trans (x.fixed a.ready.image) dataS.fixed,
    Fixed.trans (y.fixed b.ready.image) dataT.fixed⟩

#print axioms finite_start
#print axioms malformed_paired
#print axioms parsed_paired

end Crypto.BlsG2Uncompress.RISCV64
