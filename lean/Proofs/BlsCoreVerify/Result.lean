import Proofs.BlsCoreVerify.Store
import Proofs.BlsHashToG2Point.PointMap
import Proofs.BlsG2InSubgroup.Flag

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerify

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within Unchanged aligned_plus flip)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input Retained Footprint)
open Crypto.HMACSHA256 (stackRegion)

variable {l : Layout} {k : Stack} {r s : Region} {m n u : Arm64.Memory}
  {msg : Input l.hash l.msg} {dst : Input l.hash DST} {depth : Nat}
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion copyWords copied_outside words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsPairingCheck (read_stored outside_store keep_word)
open Crypto.BlsSkToPk (install Literals)
open EthLib.Cryptography.Bls (G1 G2)
variable {p xy one : Word}
open Crypto.BlsCoreVerifyPoint (parsed)
open Crypto.BlsG1Double (readPoint)
variable {a : BlsFpNeg.FieldElement} {sig : BlsG2Uncompress.Input} {code : Word}

def Result (l : Layout) (a : BlsFpNeg.FieldElement) (sig : BlsG2Uncompress.Input) (m : Arm64.Memory) :=
  m.read64 l.valid = verdict a l.msg sig

structure Checked (l : Layout) (sig : BlsG2Uncompress.Input) (m : Arm64.Memory) : Prop where
  zero : m.read64 l.valid = 0
  parsed : BlsG2Uncompress.reference sig = some (BlsG2Double.readPoint m l.r)
  member : G2.inSubgroup (BlsG2Double.decode (BlsG2Double.readPoint m l.r)) = true

structure Prepared (l : Layout) (a : BlsFpNeg.FieldElement) (sig : BlsG2Uncompress.Input)
    (m : Arm64.Memory) : Prop extends Checked l sig m where
  checkedKey : Validated a
  valid : BlsG1Neg.Valid (keyPoint a)
  negative : BlsG1Neg.Result (keyPoint a) (readPoint m l.neg)

theorem Result.keep (h : Result l a sig m) (v : l.Valid) (frame : Unchanged m n l.out) :
    Result l a sig n := (keep_word frame v.out).trans h

theorem Result.parser (h : m.read64 l.valid = 0) (code_eq : code = BlsG2Uncompress.status sig)
    (bad : code ≠ 0) : Result l a sig m := by
  unfold BlsG2Uncompress.status at code_eq
  cases eq : BlsG2Uncompress.reference sig with
  | none => exact h.trans (rejected eq).symm
  | some p =>
    rw [eq] at code_eq
    exact False.elim (bad code_eq)

theorem Result.subgroup (h : m.read64 l.valid = 0)
    (ok : BlsG2Uncompress.reference sig = some (BlsG2Double.readPoint m l.r))
    (bad : BlsG2InSubgroup.bit (G2.inSubgroup (BlsG2Double.decode (BlsG2Double.readPoint m l.r))) = 0) :
    Result l a sig m := by
  refine h.trans (outside (parsed ok) ?_).symm
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [BlsG2InSubgroup.bit,yes] at bad
  contradiction

theorem Checked.keep (h : Checked l sig m) (v : l.Valid) (saved : Unchanged m n (l.slot .signature))
    (zero : Unchanged m n l.out) : Checked l sig n := by
  have eq := keep_g2 (p := l.r) (v.slot .signature) saved
  exact ⟨(keep_word zero v.out).trans h.zero,by rw [eq];exact h.parsed,by rw [eq];exact h.member⟩

theorem Prepared.keep (h : Prepared l a sig m) (v : l.Valid) (saved : Unchanged m n (l.slot .signature))
    (negative : Unchanged m n (l.slot .negative)) (zero : Unchanged m n l.out) :
    Prepared l a sig n :=
  ⟨h.toChecked.keep v saved zero,h.checkedKey,h.valid,by rw [keep_g1 (p := l.neg) (v.slot .negative) negative];exact h.negative⟩

theorem Prepared.failure (h : Prepared l a sig m) (answer : BlsHashToG2Point.Answer l.hash m code)
    (bad : code ≠ 0) : Result l a sig m := by
  have eq : code = BlsHashToG2Point.status l.msg DST := answer.1
  unfold BlsHashToG2Point.status at eq
  cases e : BlsHashToG2Point.reference l.msg DST with
  | error err => exact h.zero.trans (hash_failure (parsed h.parsed) e).symm
  | ok q => rw [e] at eq;exact False.elim (bad eq)

theorem Prepared.hashed {phase : BlsHashToG2Point.Phase} (h : Prepared l a sig m) (s : Space l k)
    (d : depth ≤ k.depth) (f : Footprint l.hash k.child depth m n phase) : Prepared l a sig n :=
  h.keep s.layout (s.hash_keeps d f (by decide)) (s.hash_keeps d f (by decide))
    (fun p x => f.frame p (fun i => s.layout.separate p ⟨s.layout.area_in p i,x⟩)
      (fun i => s.out p ⟨Stack.child_in s.room d p i,x⟩)
      (fun _ i => s.layout.separate p ⟨s.layout.inside .hash p i,x⟩))

theorem Prepared.ready (h : Prepared l a sig m) (v : l.Valid)
    (answer : BlsHashToG2Point.Answer l.hash m 0)
    (lit : Literals m xy one) (z : (BlsFp2Mul.fieldRegion one).Valid)
    (sep : l.work.Disjoint (BlsFp2Mul.fieldRegion one)) :
    Ready l (publish l m xy one) a sig := by
  obtain ⟨agree,canonical⟩ := answer.2 rfl
  have hp := publish_keeps v m xy one (a := .signature) (by decide) (by decide)
  have hn := publish_keeps v m xy one (a := .negative) (by decide) (by decide)
  have hq := publish_keeps v m xy one (a := .hash) (by decide) (by decide)
  have er := keep_g2 (p := l.r) (v.slot .signature) hp
  have en := keep_g1 (p := l.neg) (v.slot .negative) hn
  have eq := keep_g2 (p := l.q) (v.slot .hash) hq
  refine ⟨h.checkedKey,h.valid,publish_header _ _ _ _,publish_generator v lit z sep,?_,?_,?_,?_,?_⟩
  · rw [er];exact h.parsed
  · rw [er];exact h.member
  · rw [en];exact h.negative
  · rw [eq];exact agree
  · exact (canonical.holds.preserve (v.slot .hash) hq).canonical

theorem Ready.result (h : Ready l m a sig)
    (eq : n.read64 l.valid = if BlsPairingCheck.reference (packet l m) then 1 else 0) :
    Result l a sig n := by
  rw [h.agreement] at eq
  exact eq

#print axioms Result.keep
#print axioms Result.parser
#print axioms Result.subgroup
#print axioms Checked.keep
#print axioms Prepared.keep
#print axioms Prepared.failure
#print axioms Prepared.hashed
#print axioms Prepared.ready
#print axioms Ready.result

end Crypto.BlsCoreVerify
