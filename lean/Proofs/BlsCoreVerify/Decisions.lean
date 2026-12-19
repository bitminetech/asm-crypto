import Proofs.BlsCoreVerify.Child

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
open Crypto.BlsG1Affine (decode)
open Crypto.BlsG1Double (readPoint)
variable {a : BlsFpNeg.FieldElement} {sig : BlsG2Uncompress.Input} {code : Word}


open Crypto.BlsG2InSubgroup (bit)

structure Parsed (l : Layout) (sig : BlsG2Uncompress.Input) (m : Arm64.Memory) : Prop where
  zero : m.read64 l.valid = 0
  point : BlsG2Uncompress.reference sig = some (BlsG2Double.readPoint m l.r)

theorem Parsed.keep (h : Parsed l sig m) (v : l.Valid) (r : Unchanged m n (l.slot .signature))
    (o : Unchanged m n l.out) : Parsed l sig n :=
  ⟨(keep_word o v.out).trans h.zero,by rw [keep_g2 (p := l.r) (v.slot .signature) r];exact h.point⟩

theorem Parsed.curve (h : Parsed l sig m) :
    BlsG2Double.onCurve (BlsG2Double.decode (BlsG2Double.readPoint m l.r)) :=
  BlsG2Uncompress.output_onCurve h.point

theorem parser_code (sig : BlsG2Uncompress.Input) :
    BlsG2Uncompress.status sig = if (BlsG2Uncompress.reference sig).isSome then 0#64 else 10#64 := rfl

theorem hash_code (l : Layout) :
    BlsHashToG2Point.status l.msg DST =
      if (BlsHashToG2Point.reference l.msg DST).toOption.isSome then 0#64 else 10#64 := rfl

theorem parser_decision (v : Space l k) (room : 16 ≤ k.own)
    (f : Child k depth (l.slot .signature) m n)
    (zero : m.read64 l.valid = 0) (status : code = BlsG2Uncompress.status sig)
    (body : ∀ p, BlsG2Uncompress.reference sig = some p → BlsG2Double.readPoint n l.r = p) :
    Trail l k m n ∧ (code = 0 → Parsed l sig n) ∧ (code ≠ 0 → Result l a sig n) := by
  obtain ⟨path,out⟩ := f.slot v room (v.layout.inside .signature)
  have z := (keep_word out v.layout.out).trans zero
  refine ⟨path,?_,Result.parser z status⟩
  intro ok
  refine ⟨z,?_⟩
  cases e : BlsG2Uncompress.reference sig with
  | none => rw [parser_code,e] at status; exact False.elim (by rw [ok] at status;contradiction)
  | some p => rw [body p e]

theorem subgroup_decision (v : Space l k) (room : 16 ≤ k.own)
    (f : Child k depth (flag k) m n) (h : Parsed l sig m)
    (value : BlsG2Double.onCurve (BlsG2Double.decode (BlsG2Double.readPoint m l.r)) →
      n.read64 k.body = bit (G2.inSubgroup (BlsG2Double.decode (BlsG2Double.readPoint m l.r)))) :
    Trail l k m n ∧ (n.read64 k.body = 0 → Result l a sig n) ∧ (n.read64 k.body ≠ 0 → Checked l sig n) := by
  obtain ⟨path,out,kept⟩ := f.local_flag v room
  have g := h.keep v.layout kept out
  have eq := value h.curve
  rw [← keep_g2 (p := l.r) (v.layout.slot .signature) kept] at eq
  refine ⟨path,fun bad => Result.subgroup g.zero g.point (eq.symm.trans bad),?_⟩
  intro nonzero
  refine ⟨g.zero,g.point,?_⟩
  by_contra bad
  rw [bit,if_neg bad] at eq
  exact nonzero eq

structure KeyReady (l : Layout) (a : BlsFpNeg.FieldElement) (sig : BlsG2Uncompress.Input)
    (m : Arm64.Memory) : Prop extends Checked l sig m where
  accepted : Validated a
  key : readPoint m l.q = keyPoint a

theorem key_decision (v : Space l k) (room : 16 ≤ k.own)
    (f : Child k depth (stagedKey l) m n) (h : Checked l sig m)
    (status : code = BlsKeyValidatePoint.status a)
    (output : ∀ p, BlsKeyValidatePoint.reference a = some p → readPoint n l.q = p) :
    Trail l k m n ∧ (code ≠ 0 → Result l a sig n) ∧ (code = 0 → KeyReady l a sig n) := by
  obtain ⟨path,out⟩ := f.slot v room v.layout.staged_in
  have kept := f.keeps v.room (v.saved .signature) (fun p hit =>
    v.layout.distinct (by decide : Slot.hash ≠ Slot.signature) p ⟨v.layout.in_hash p hit.1,hit.2⟩)
  have g := h.keep v.layout kept out
  subst code
  exact ⟨path,fun bad => g.zero.trans (key_rejected bad).symm,
    fun ok => ⟨g,key_status ok,output _ (key_status ok)⟩⟩

theorem negate_decision (v : Space l k) (room : 16 ≤ k.own)
    (f : Child k depth (l.slot .negative) m n) (h : Checked l sig m)
    (ok : Validated a) (key : readPoint m l.q = keyPoint a)
    (value : BlsG1Neg.Result (readPoint m l.q) (readPoint n l.neg)) :
    Trail l k m n ∧ Prepared l a sig n := by
  obtain ⟨path,out⟩ := f.slot v room (v.layout.inside .negative)
  have kept := f.keeps v.room (v.saved .signature)
    (v.layout.distinct (by decide : Slot.negative ≠ Slot.signature))
  rw [key] at value
  exact ⟨path,h.keep v.layout kept out,ok,ok.valid,value⟩

theorem hash_decision {phase : BlsHashToG2Point.Phase} (v : Space l k) (room : 16 ≤ k.own)
    (d : depth ≤ k.depth) (f : Footprint l.hash k.child depth m n phase)
    (h : Prepared l a sig m) (answer : BlsHashToG2Point.Answer l.hash n code) :
    Trail l k m n ∧ Prepared l a sig n ∧ (code ≠ 0 → Result l a sig n) := by
  have next := h.hashed v d f
  exact ⟨Trail.hash v room d f,next,next.failure answer⟩

#print axioms Parsed.keep
#print axioms Parsed.curve
#print axioms parser_code
#print axioms hash_code
#print axioms parser_decision
#print axioms subgroup_decision
#print axioms key_decision
#print axioms negate_decision
#print axioms hash_decision

end Crypto.BlsCoreVerify
