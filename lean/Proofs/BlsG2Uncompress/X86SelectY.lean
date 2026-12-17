import Proofs.BlsG2Uncompress.X86NegPoint

set_option maxRecDepth 25000
set_option maxHeartbeats 980000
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

open Crypto.BlsFp2NegStandard.X86_64
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)
open Crypto.X86_64.Linked (sumFamily)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Add (Coefficients)

def selected (a : Cpu) (x z : Element) : BlsG2Neg.Point :=
  ⟨x, if signValue z = signWord (inputBytes a)[0] then z else packed (BlsFp2NegStandard.reference z), one⟩

structure Selected (fast : Bool) (base : Val) (wa : Authority) (a : Cpu) (ev : List Event)
    (t : Cpu) (x z : Element) : Prop where
  path : LinkedReplay (completedFamily fast base) wa a ev t
  next : Reached fast base (returnOffset true) wa a t
  point : readPoint (byteView t.mem) (a.regs.get .rbp) = selected a x z

theorem Decision.sign_match (p : Decision fast base wa a ev s x z) (same : signValue z = signWord (inputBytes a)[0]) :
    Selected fast base wa a ev s x z := by
  have next := p.next
  rw [signNext, if_pos same] at next
  exact ⟨p.path.sumLeft _, next, by rw [selected, if_pos same]; exact p.point⟩

theorem Decision.mismatch (p : Decision fast base wa a ev s x z) (ne : signValue z ≠ signWord (inputBytes a)[0]) :
    Reached fast base CallSite.negate.start wa a s := by
  have next := p.next
  rw [signNext, if_neg ne] at next
  exact next

theorem Decision.negated (p : Decision fast base wa a ev s x z) (room : NegInputs fast base wa a)
    (ne : signValue z ≠ signWord (inputBytes a)[0]) (h : Invoke fast base .negate wa a s args t)
    (call : NegCall (CallSite.negate.target fast base) wa t trail u) :
    Selected fast base wa a (ev ++ args ++ trail) u x z := by
  have path := p.path.append ((wrapper_root h.path).sumLeft _)
  refine ⟨(path.sumLeft _).append (call.path.sumRight _), h.after room.call.code call.path call.frame, ?_⟩
  rw [selected, if_neg ne]
  exact call.point h room p

theorem select_paired (pair : HeaderPair fast base ra rb a b)
    (p : Decision fast base wa a ev s x z) (q : Decision fast base wb b ev t x z)
    (l : NegInputs fast base wa a) (r : NegInputs fast base wb b) (valid : BlsG2Neg.ValidCoordinate z) :
    ∃ e u v, e.length ≤ ev.length + 101 ∧ Selected fast base wa a e u x z ∧ Selected fast base wb b e v x z := by
  by_cases ok : signValue z = signWord (inputBytes a)[0]
  · exact ⟨_, _, _, Nat.le_add_right _ _, p.sign_match ok, q.sign_match (by rw [← pair.data]; exact ok)⟩
  have ne : signValue z ≠ signWord (inputBytes b)[0] := by rw [← pair.data]; exact ok
  obtain ⟨args, u, v, le, h, j⟩ := paired_invoke (p.mismatch ok) (q.mismatch ne) l.call r.call pair.cursor.stack
  obtain ⟨trail, m, n, count, one, two⟩ := neg_pair (h.neg_ready p l valid) (j.neg_ready q r valid)
    (h.child.neg_public j.child pair.cursor.stack pair.cursor.output)
  refine ⟨_, _, _, ?_, p.negated l ok h one, q.negated r ne j two⟩
  rw [List.length_append, List.length_append, count]
  omega

structure Accepted (a t : Cpu) : Prop where
  result : reference (inputBytes a) = some (readPoint (byteView t.mem) (a.regs.get .rbp))
  status : t.regs.get .rax = 0#64
  stack : t.regs.get .rsp = a.regs.get .rsp + 408#64 + 48#64 + 8#64
  live : t.ms = none
  restored : Restored (a.regs.get .rsp) t

theorem Selected.accept (p : Selected fast base wa a ev s x z)
    (expected : reference (inputBytes a) = some (selected a x z)) (exit : ExitFacts true s t) :
    Accepted a t := by
  refine ⟨?_, exit.status, by rw [exit.stack, p.next.cursor.stack], exit.live, ?_⟩
  · rw [exit.memory, p.point]; exact expected
  · rw [← p.next.cursor.stack]; exact exit.restored

theorem accept_paired (pair : HeaderPair fast base ra rb a b)
    (p : Selected fast base wa a ev s x z) (q : Selected fast base wb b ev t x z)
    (ca : CodeAuthority (instructions fast) base wa) (cb : CodeAuthority (instructions fast) base wb)
    (l : ReturnRoom wa a) (r : ReturnRoom wb b)
    (expected : reference (inputBytes a) = some (selected a x z)) :
    ∃ e u v, LinkedReplay (completedFamily fast base) wa a e u ∧
      LinkedReplay (completedFamily fast base) wb b e v ∧ e.length = ev.length + 9 ∧ Accepted a u ∧ Accepted b v := by
  have cursor : StoreCursor fast base (returnOffset true) s t :=
    ⟨p.next.cursor.pc, q.next.cursor.pc, p.next.image, q.next.image, p.next.cursor.live, q.next.cursor.live,
      p.next.cursor.stack.trans (pair.cursor.stack.trans q.next.cursor.stack.symm),
      p.next.cursor.output.trans (pair.cursor.output.trans q.next.cursor.output.symm)⟩
  obtain ⟨_, one, two, len, left, right⟩ := cursor.finish true ca cb
    (l.advance p.next.kept p.next.cursor.stack) (r.advance q.next.kept q.next.cursor.stack)
  have other : reference (inputBytes b) = some (selected b x z) := by
    unfold selected at expected ⊢
    rw [← pair.data]
    exact expected
  exact ⟨_, _, _, p.path.append (wrapper_completed one), q.path.append (wrapper_completed two),
    by rw [List.length_append, len], p.accept expected left, q.accept other right⟩

#print axioms Decision.sign_match
#print axioms Decision.mismatch
#print axioms Decision.negated
#print axioms select_paired
#print axioms Selected.accept
#print axioms accept_paired

end Crypto.BlsG2Uncompress.X86_64
