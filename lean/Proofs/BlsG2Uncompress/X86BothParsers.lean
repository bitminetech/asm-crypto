import Proofs.BlsG2Uncompress.X86ParserFrame

set_option maxRecDepth 25000
set_option maxHeartbeats 860000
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


open Crypto.BlsFp6Neg (readFp2)

structure ParseInputs (fast : Bool) (base : Val) (ra : Authority) (s : Cpu) : Prop
    extends ParserStart fast base ra s where
  area : EncodingArea ra s
  bounds : WorkBounds s

structure HighParsed (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : ParsingPath fast base ra a ev t
  result : ∃ s, HighEntry fast base a s ∧ Parsed base true a s t

theorem high_paired (pair : HeaderPair fast base ra rb a b) (left : ParseInputs fast base ra a)
    (right : ParseInputs fast base rb b) (same : a.regs.get .rbx = b.regs.get .rbx)
    (compressed : (headerByte a).getLsbD 7 = true) (ordinary : (headerByte a).getLsbD 6 = false) :
    ∃ x y trail, HighParsed fast base ra a trail x ∧ HighParsed fast base rb b trail y ∧ trail.length ≤ 10061 := by
  obtain ⟨s, t, front, p, q, count, ha, hb⟩ := pair.through_encoding compressed ordinary same
    left.area right.area left.access right.access left.target
  have first : ParsingPath fast base ra a front s := .wrapper p
  have last : ParsingPath fast base rb b front t := .wrapper q
  obtain ⟨x, y, tail, pa, pb, fa, fb, n⟩ :=
    parse_paired left.toParserStart right.toParserStart pair.cursor.stack pair.data first last ha.parser hb.parser
  exact ⟨x, y, _, ⟨first.append pa, s, ha, fa⟩, ⟨last.append pb, t, hb, fb⟩,
    by rw [List.length_append]; omega⟩

theorem low_pc {hi : FieldElement} (h : Parsed base true a s t) (ok : coefficient true a = some hi) :
    t.rip = base + BitVec.ofNat 64 CallSite.parseLow.start := by
  rw [h.pc_ok ok, parserLink, BitVec.add_assoc]; rfl

theorem low_target (h : X86.canonical (parserAddress fast base) = true) :
    X86.canonical (CallSite.parseLow.target fast base) = true := by cases fast <;> exact h

structure LowParsed (base : Val) (hi : FieldElement) (a t : Cpu) : Prop where
  result : ∃ s, Parsed base false a s t ∧
    (readWords (byteView s.mem) (a.regs.get .rsp + 48#64)).bytes = hi

theorem low_paired (pair : HeaderPair fast base ra rb a b) (left : ParseInputs fast base ra a)
    (right : ParseInputs fast base rb b) (ha : HighParsed fast base ra a ev s)
    (hb : HighParsed fast base rb b ev t) {hi : FieldElement} (ok : coefficient true a = some hi) :
    ∃ x y trail, ParsingPath fast base ra a trail x ∧ ParsingPath fast base rb b trail y ∧
      LowParsed base hi a x ∧ LowParsed base hi b y ∧ trail.length ≤ ev.length + 10006 := by
  obtain ⟨_, frontA, fa⟩ := ha.result
  obtain ⟨_, frontB, fb⟩ := hb.result
  have also : coefficient true b = some hi := by rw [coefficient, ← pair.data]; exact ok
  have posa := low_pc fa ok
  have posb := low_pc fb also
  have sp := fa.stack.trans (pair.cursor.stack.trans fb.stack.symm)
  obtain ⟨calls, p, q, n⟩ := invoke_paired .parseLow posa posb fa.live fb.live sp
    (left.kept ha.path) (right.kept hb.path) left.code right.code
    ((fa.link left.access).invoke .parseLow posa fa.live left.code)
    ((fb.link right.access).invoke .parseLow posb fb.live right.code)
  obtain ⟨ea, highA⟩ := fa.low_entry left.bounds frontA
    (entered_effect .parseLow posa fa.live (low_target left.target)) ok
  obtain ⟨eb, highB⟩ := fb.low_entry right.bounds frontB
    (entered_effect .parseLow posb fb.live (low_target right.target)) also
  have first := ha.path.append (.wrapper p)
  have last := hb.path.append (.wrapper q)
  obtain ⟨x, y, tail, pa, pb, da, db, count⟩ :=
    parse_paired left.toParserStart right.toParserStart pair.cursor.stack pair.data first last ea eb
  exact ⟨x, y, _, first.append pa, last.append pb, ⟨_, da, highA⟩, ⟨_, db, highB⟩,
    by rw [List.length_append, List.length_append]; omega⟩

structure SquareInput (base : Val) (s t : Cpu) (x : Crypto.BlsFp2Add.Element) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 CallSite.square.start
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  value : (readFp2 (byteView t.mem) (s.regs.get .rsp)).bytes = x

theorem LowParsed.success {hi lo : FieldElement} (h : LowParsed base hi a t) (room : WorkBounds a)
    (ok : coefficient false a = some lo) : SquareInput base a t ⟨lo,hi⟩ := by
  obtain ⟨_, parsed, before⟩ := h.result
  exact ⟨by rw [parsed.pc_ok ok, parserLink, BitVec.add_assoc]; rfl, parsed.live, parsed.stack,
    parsed.input, parsed.output, parsed.header, parsed.both room before ok⟩

#print axioms high_paired
#print axioms low_pc
#print axioms low_target
#print axioms low_paired
#print axioms LowParsed.success

end Crypto.BlsG2Uncompress.X86_64
