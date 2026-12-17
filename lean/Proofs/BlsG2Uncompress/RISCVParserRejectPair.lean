import Proofs.BlsG2Uncompress.RISCVParserReject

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

inductive FailedParse (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | failure {high events t back}
      (parsed : Parsing base (finiteEntry s) high events t)
      (bad : coefficient high (finiteEntry s) = none)
      (exit : Replay base t back (returned false t)) :
      FailedParse base s (events ++ back) (returned false t)

theorem rejected_pair (left : FiniteCaller base s) (right : FiniteCaller base t)
    (same : ParsePublic (finiteEntry s) (finiteEntry t))
    (bad : coefficient high (finiteEntry s) = none)
    (pa : Parsing base (finiteEntry s) high events a)
    (pb : Parsing base (finiteEntry t) high events b) :
    ∃ ev u v, ev.length ≤ parseLimit + 100 ∧ FailedParse base s ev u ∧ FailedParse base t ev v ∧
      ParserRejected s u ∧ ParserRejected t v := by
  have invalid := (same.coefficients high).symm.trans bad
  have posa : a.pc = base + 0x20e#64 := by rw [pa.position left.initial.access left.initial.space, bad]; rfl
  have posb : b.pc = base + 0x20e#64 := by rw [pb.position right.initial.access right.initial.space, invalid]; rfl
  have sa := left.initial.ready.advance pa.stable
  have sb := right.initial.ready.advance pb.stable
  have stack := (pa.anchors left.initial.access).stack.trans
    ((same.flow.regs 2#5 (by decide)).trans (pb.anchors right.initial.access).stack.symm)
  obtain ⟨_, n, x, y⟩ := finish_paired false a b posa posb stack sa.image sb.image sa.grants sb.grants
    (pa.restore_reads left) (pb.restore_reads right)
  refine ⟨_, _, _, ?_, .failure pa bad x, .failure pb invalid y, pa.rejected left bad x, pb.rejected right invalid y⟩
  rw [List.length_append]
  apply Nat.add_le_add _ n
  have bound := pa.length
  unfold parseLimit at *
  split at bound <;> omega

theorem failed_parse_paired (left : FiniteCaller base s) (right : FiniteCaller base t)
    (same : ParsePublic (finiteEntry s) (finiteEntry t))
    (failed : coefficient true (finiteEntry s) = none ∨ coefficient false (finiteEntry s) = none) :
    ∃ ev u v, ev.length ≤ parseLimit + 100 ∧ FailedParse base s ev u ∧ FailedParse base t ev v ∧
      ParserRejected s u ∧ ParserRejected t v := by
  cases hi : coefficient true (finiteEntry s) with
  | none =>
    obtain ⟨_, _, _, p, q⟩ := high_pair left.initial right.initial same
    exact rejected_pair left right same hi p q
  | some x =>
    have bad := failed.resolve_left (by rw [hi]; simp)
    obtain ⟨_, _, _, p, q⟩ := low_pair left.initial right.initial same hi
    exact rejected_pair left right same bad p q

structure RejectedEncoding (s t : CPU) : Prop extends SerialResult s t, SerialABI s t where
  failed : reference (callerBytes s) = none
  fixed : Fixed s t
  output : ∀ p, (callerOutput s).Contains p → t.mem.cells p = s.mem.cells p

theorem ParserRejected.at_entry {front} (result : ParserRejected s t)
    (mem : CallerMemory s) (image : CodeLoadedAt base s)
    (init : Replay base s front (finiteEntry s)) : RejectedEncoding s t :=
  ⟨result.toSerialResult, result.toSerialABI, result.failed, Fixed.trans (init.fixed image) result.fixed,
    result.unchanged mem⟩

theorem HeaderResult.at_entry (result : HeaderResult s t) (mem : CallerMemory s)
    (bad : reference (callerBytes s) = none) : RejectedEncoding s t :=
  ⟨result.toSerialResult, result.toSerialABI, bad, result.fixed, fun p hit =>
    result.outside p (fun stack => mem.stackOutput p ⟨saved_in_caller_stack mem p stack, hit⟩)⟩

#print axioms rejected_pair
#print axioms failed_parse_paired
#print axioms ParserRejected.at_entry
#print axioms HeaderResult.at_entry

end Crypto.BlsG2Uncompress.RISCV64
