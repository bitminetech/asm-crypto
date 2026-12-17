import Proofs.BlsG2Uncompress.X86FinitePath
import Proofs.BlsG2Uncompress.X86InfinityABI

set_option maxRecDepth 25000
set_option maxHeartbeats 950000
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
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants wrapper_replay_image)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
variable {wa wb : Authority}

variable {hi lo : FieldElement}

open Crypto.HMACSHA256.X86_64 (savedBase)
variable {ca cb : Authority}

structure BodyRoom (fast : Bool) (base : Val) (ra wa : Authority) (a : Cpu) : Prop where
  ordinary : FiniteRoom fast base ra wa a
  infinity : SafeStore base wa a
  input : InputAccess wa a
  rollback : Frozen ra (pointRegion (a.regs.get .rbp))

def BodyResult (a t : Cpu) : Prop :=
  Accepted a t ∨ Failed a t ∧ ∀ p, (pointRegion (a.regs.get .rbp)).Contains p → t.mem.read p = a.mem.read p

theorem Rejected.body (h : Rejected a t) : BodyResult a t :=
  .inr ⟨⟨h.result, h.status, h.stack, h.live, h.restored⟩, by intro p _; rw [h.memory]⟩

theorem AcceptedInfinity.body (h : AcceptedInfinity a t) : BodyResult a t :=
  .inl ⟨h.result, h.status, h.stack, h.live, h.restored⟩

theorem HeaderPair.change_rights (pair : HeaderPair fast base ca cb a b)
    (ea : CodeAuthority (instructions fast) base ra) (eb : CodeAuthority (instructions fast) base rb) :
    HeaderPair fast base ra rb a b :=
  ⟨pair.cursor, ea, eb, pair.invalid, pair.finite, pair.data, pair.headA, pair.headB⟩

def bodyLimit (fast : Bool) := 114 + finiteLimit fast

def BodyPair (fast : Bool) (base : Val) (wa wb : Authority) (a b : Cpu) :=
  ∃ e u v, LinkedReplay (completedFamily fast base) wa a e u ∧
    LinkedReplay (completedFamily fast base) wb b e v ∧
    e.length ≤ bodyLimit fast ∧ BodyResult a u ∧ BodyResult b v

theorem body_rejected (p : LinkedReplay (profileWrapperFamily fast base) wa a ev s)
    (q : LinkedReplay (profileWrapperFamily fast base) wb b ev t)
    (len : ev.length ≤ 114) (x : Rejected a s) (y : Rejected b t) : BodyPair fast base wa wb a b :=
  ⟨_, _, _, wrapper_completed p, wrapper_completed q, len.trans (Nat.le_add_right _ _), x.body, y.body⟩

theorem ordinary_body (pair : HeaderPair fast base wa wb a b)
    (l : BodyRoom fast base ra wa a) (r : BodyRoom fast base rb wb b)
    (head : FiniteHeader a) (same : a.regs.get .rbx = b.regs.get .rbx) : BodyPair fast base wa wb a b := by
  have inner := pair.change_rights l.ordinary.parse.code r.ordinary.parse.code
  rcases finite_paired inner l.ordinary r.ordinary head same with bad | ok
  · obtain ⟨_, _, _, p, q, len, x, y⟩ := bad
    exact ⟨_, _, _, broaden l.ordinary.copy.sub p, broaden r.ordinary.copy.sub q,
      len.trans (Nat.le_add_left _ _), .inr ⟨x, fun addr hit => preserved p addr (l.rollback addr hit)⟩,
      .inr ⟨y, fun addr hit => preserved q addr (r.rollback addr hit)⟩⟩
  · obtain ⟨_, _, _, p, q, len, x, y⟩ := ok
    exact ⟨_, _, _, p, q, len.trans (Nat.le_add_left _ _), .inl x, .inl y⟩

theorem infinity_body (pair : HeaderPair fast base wa wb a b)
    (l : BodyRoom fast base ra wa a) (r : BodyRoom fast base rb wb b)
    (ha : Started fast base s a) (hb : Started fast base t b) (la : s.ms = none) (lb : t.ms = none)
    (head : headerByte a = 0xc0#8) (same : a.regs.get .rbx = b.regs.get .rbx) :
    BodyPair fast base wa wb a b := by
  have tail := pair.tail head same l.input r.input
  cases ok : tailOK a with
  | true =>
    obtain ⟨_, p, q, len, x, y, _, _⟩ :=
      tail.accept ok l.ordinary.success l.infinity r.infinity ha hb la lb
    exact ⟨_, _, _, wrapper_completed p, wrapper_completed q, len.le.trans (Nat.le_add_right _ _), x.body, y.body⟩
  | false =>
    obtain ⟨_, _, _, _, _, first, second⟩ :=
      profile_paired_scan_and_tail tail.cursor tail.ea tail.eb tail.invalid tail.finite tail.stack tail.output
    obtain ⟨_, p, q, len, x, y⟩ := profile_paired_invalid_scan_return tail ok
      (first.restore l.infinity.restore) (second.restore r.infinity.restore)
    exact body_rejected p q (by omega) x y

theorem body_paired (pair : HeaderPair fast base ca cb a b)
    (l : BodyRoom fast base ra wa a) (r : BodyRoom fast base rb wb b)
    (ha : Started fast base s a) (hb : Started fast base t b) (la : s.ms = none) (lb : t.ms = none)
    (same : a.regs.get .rbx = b.regs.get .rbx) : BodyPair fast base wa wb a b := by
  have inner := pair.change_rights l.ordinary.copy.code r.ordinary.copy.code
  cases compressed : (headerByte a).getLsbD 7 with
  | false =>
    obtain ⟨_, _, _, p, q, len, x, y⟩ := inner.uncompressed l.infinity.restore r.infinity.restore compressed
    exact body_rejected p q (by omega) x y
  | true =>
    cases infinity : (headerByte a).getLsbD 6 with
    | false => exact ordinary_body inner l r ⟨compressed, infinity⟩ same
    | true =>
      by_cases head : headerByte a = 0xc0#8
      · exact infinity_body inner l r ha hb la lb head same
      obtain ⟨_, _, _, p, q, len, x, y⟩ := inner.bad_infinity l.infinity.restore r.infinity.restore compressed infinity head
      exact body_rejected p q (by omega) x y

#print axioms Rejected.body
#print axioms AcceptedInfinity.body
#print axioms HeaderPair.change_rights
#print axioms body_rejected
#print axioms ordinary_body
#print axioms infinity_body
#print axioms body_paired

end Crypto.BlsG2Uncompress.X86_64
