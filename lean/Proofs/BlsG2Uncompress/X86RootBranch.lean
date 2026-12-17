import Proofs.BlsG2Uncompress.X86RootEntry

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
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
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFp2Sqrt.X86_64
open Crypto.BlsFpMul.X86_64 (Readable)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64.Linked (sumFamily)
variable {args trail : List Event}

def rootNext (x : Element) := if (solve x).isSome then CallSite.sign.start else 0x5c3

structure RootBranch (fast : Bool) (base : Val) (ra : Authority) (a : Cpu)
    (ev : List Event) (t : Cpu) (x : Element) : Prop where
  path : LinkedReplay (rootFamily fast base) ra a ev t
  next : Reached fast base (rootNext x) ra a t
  value : coord a t 0 = x
  output : ∀ y, solve x = some y → coord a t 96 = packed y

theorem Rooted.branch (p : Rooted fast base ra a ev s x)
    (code : CodeAuthority (instructions fast) base ra)
    (path : LinkedReplay (profileWrapperFamily fast base) ra s trail t) (r : Routed .sqrt s t) :
    RootBranch fast base ra a (ev ++ trail) t x := by
  have h := p.next.cursor
  refine ⟨p.path.append (wrapper_root path), ⟨⟨?_, r.live, ?_, ?_, ?_, ?_⟩,
    p.next.kept.trans (preserved path), path.keeps_code ⟨code.code, code.separate⟩ p.next.image⟩, ?_, ?_⟩
  · rw [r.pc, h.pc, p.status, rootNext]
    cases (solve x).isSome
    · simp only [Bool.false_eq_true, if_false, show (10#64 : Val) ≠ 0 by decide, BitVec.add_assoc]
      rfl
    · simp only [if_true, BitVec.add_assoc]
      rfl
  · rw [r.registers]; exact h.stack
  · rw [r.registers]; exact h.input
  · rw [r.registers]; exact h.output
  · rw [r.registers]; exact h.header
  · rw [coord, r.memory]; exact p.value
  · intro y ok
    rw [coord, r.memory]; exact p.output y ok

theorem branch_paired (pair : HeaderPair fast base ra rb a b)
    (p : Rooted fast base ra a ev s x) (q : Rooted fast base rb b ev t x) :
    ∃ e u v, e.length = ev.length + 2 ∧ RootBranch fast base ra a e u x ∧ RootBranch fast base rb b e v x := by
  obtain ⟨trail, one, two, r, w, len⟩ := status_paired fast .sqrt s t p.next.cursor.pc q.next.cursor.pc
    p.next.cursor.live q.next.cursor.live p.next.image q.next.image pair.ea pair.eb pair.invalid
  exact ⟨_, _, _, by rw [List.length_append, len], p.branch pair.ea one r, q.branch pair.eb two w⟩

theorem RootBranch.reject (p : RootBranch fast base ra a ev s x) (bad : solve x = none) :
    RejectionReady base a s := by
  have h := p.next.cursor
  refine ⟨?_, h.live, h.stack, h.output⟩
  rw [h.pc, rootNext, bad]; rfl

theorem RootBranch.accept (p : RootBranch fast base ra a ev s x) {y : Nat × Nat} (ok : solve x = some y) :
    Reached fast base CallSite.sign.start ra a s := by
  have h := p.next
  rw [rootNext, ok] at h
  exact h

private theorem after_coefficients (f : Element → Option (Nat × Nat)) (head : UInt8) (hi lo : FieldElement) :
    finiteWith f head (some hi) (some lo) = (f ⟨lo, hi⟩).map (Crypto.BlsG2Uncompress.finish head ⟨lo, hi⟩) :=
  rfl

theorem FiniteHeader.after_parse (h : FiniteHeader a) {hi lo : FieldElement}
    (highOk : coefficient true a = some hi) (lowOk : coefficient false a = some lo) :
    reference (inputBytes a) = (solve ⟨lo, hi⟩).map (finish (inputBytes a)[0] ⟨lo, hi⟩) := by
  rw [h.spec, highOk, lowOk]
  exact after_coefficients solve _ hi lo

theorem reject_root (pair : HeaderPair fast base ra rb a b)
    (roomA : ReturnRoom ra a) (roomB : ReturnRoom rb b) (head : FiniteHeader a) {hi lo : FieldElement}
    (highOk : coefficient true a = some hi) (lowOk : coefficient false a = some lo)
    (p : RootBranch fast base ra a ev s ⟨lo,hi⟩) (q : RootBranch fast base rb b ev t ⟨lo,hi⟩)
    (bad : solve ⟨lo,hi⟩ = none) :
    ∃ e u v, LinkedReplay (rootFamily fast base) ra a e u ∧ LinkedReplay (rootFamily fast base) rb b e v ∧
      e.length = ev.length + 9 ∧ Failed a u ∧ Failed b v := by
  have fail : reference (inputBytes a) = none := by rw [head.after_parse highOk lowOk, bad]; rfl
  obtain ⟨_, lastA, lastB, size, x, y⟩ := reject_finite pair (p.reject bad) (q.reject bad)
    p.next.image q.next.image (roomA.advance p.next.kept p.next.cursor.stack)
    (roomB.advance q.next.kept q.next.cursor.stack) fail
  exact ⟨_, _, _, p.path.append (wrapper_root lastA), q.path.append (wrapper_root lastB),
    by rw [List.length_append, size], x, y⟩

#print axioms Rooted.branch
#print axioms branch_paired
#print axioms RootBranch.reject
#print axioms RootBranch.accept
#print axioms FiniteHeader.after_parse
#print axioms reject_root

end Crypto.BlsG2Uncompress.X86_64
