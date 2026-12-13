import Proofs.Ed25519Verify.X86Negation

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointMul (Affine normalize)
open EthLib.Base.ByteOrder (ofLE)
open Native (Replay vectorRun vectorTrace)

def decodeBound := Crypto.Ed25519.PointDecode.X86_64.instructionBound

def reduceCount := 3 + Crypto.Ed25519.ScalarReduce.X86_64.code.length +
  3 * ScalarMul.X86_64.code.length + ScalarAdd.X86_64.code.length

def prefixBound (messageSize : Nat) := 13000 * messageSize + 930050 + decodeBound + reduceCount

structure KeyAt (root s : Cpu) : Prop where
  key : ∃ (aff : Affine) (formed : WellFormed (stackPoint s 0)),
    Reference.Ed25519VerifyRFC.decode (inputBytes root) = some aff ∧
      normalize (stackPoint s 0) formed = aff

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
attribute [local irreducible] stackPoint PointMul.normalize in
theorem KeyAt.move {root s t : Cpu} (key : KeyAt root s) (same : stackPoint t 0 = stackPoint s 0) :
    KeyAt root t := by
  obtain ⟨aff, well, decoded, value⟩ := key.key
  have transport (x y : PointEncode.PointBytes) (eq : x = y)
      (h : WellFormed y) (v : normalize y h = aff) :
      ∃ hh : WellFormed x, normalize x hh = aff := by subst x; exact ⟨h, v⟩
  obtain ⟨formed, result⟩ := transport _ _ same well value
  exact ⟨⟨aff, formed, decoded, result⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
attribute [local irreducible] pointAt fieldAt hashDigest hashPrefix in
theorem EntryInput.acceptedPrefix {profile base scope root other}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (pub : SamePublic a b) {words : ArgPoint}
    (decoded : decodeCalls (inputBytes root) = some words)
    (small : ofLE (signatureS root) < ScalarAdd.order) :
    ∃ s t seen, Cursor base root scope seen s Stage.baseMul.start ∧
      Cursor base other scope seen t Stage.baseMul.start ∧ KeyAt root s ∧ KeyAt other t ∧
      fieldAt s (s.regs.get .rsp + 448#64) = reducedDigest a ∧
      fieldAt t (t.regs.get .rsp + 448#64) = reducedDigest b ∧ seen.length ≤ prefixBound a.message.bytes.size := by
  obtain ⟨l, r, front, lp, rp, count, dl, dr⟩ := a.decode_pair_from_root b pub.stack pub.key pub.keyBytes
  have decodedR : decodeCalls (inputBytes other) = some words := pub.keyBytes ▸ decoded
  have smallR : ofLE (signatureS other) < ScalarAdd.order := pub.scalarBytes ▸ small
  have goodL : (decodeCalls (inputBytes root)).isSome = true := by rw [decoded]; rfl
  have goodR : (decodeCalls (inputBytes other)).isSome = true := by rw [decodedR]; rfl
  have zeroL : l.regs.get .rax = 0#64 := by rw [dl.status, a.rootDecodeBytes, decoded]; rfl
  have zeroR : r.regs.get .rax = 0#64 := by rw [dr.status, b.rootDecodeBytes, decodedR]; rfl
  obtain ⟨keyL, lregs, lLive, lPC, _, lmem⟩ := a.keyGateRun lp (a.decodedRegisters dl) dl.pc dl.live
  obtain ⟨keyR, rregs, rLive, rPC, _, rmem⟩ := b.keyGateRun rp (b.decodedRegisters dr) dr.pc dr.live
  simp only [zeroL, if_true] at lPC
  simp only [zeroR, if_true] at rPC
  have sameScalar := scalar_gate_public lLive rLive (lPC.trans rPC.symm)
    (lregs.signature.trans (pub.signature ▸ rregs.signature.symm))
  obtain ⟨_, _, _, _, lscalar⟩ := a.scalarGateRun (lp.append keyL) lregs lPC lLive
  obtain ⟨_, _, _, _, rscalar⟩ := b.scalarGateRun (rp.append keyR) rregs rPC rLive
  let leftGate := a.acceptGates lp dl goodL small
  let rightGate := b.acceptGates rp dr goodR smallR
  have both := a.vectorPair .prefix b leftGate (sameScalar.symm ▸ rightGate) pub.stack pub.signature pub.key
  have lPref := a.prefixBytes leftGate
  have rPref := b.prefixBytes rightGate
  have stackL := both.1.regs.stack.trans leftGate.regs.stack.symm
  have stackR := both.2.regs.stack.trans rightGate.regs.stack.symm
  obtain ⟨s, t, eh, hs, ht, hashCost, dh, dt, mh, mt⟩ :=
    a.hashCursor b both.1 both.2 (by simpa only [stackL] using lPref) (by simpa only [stackR] using rPref)
      pub.stack pub.descriptor pub.messageOffset pub.messageSize
  obtain ⟨s', t', er, sl, sr, reduceCost, digestL, digestR, redL, redR⟩ :=
    a.reduceCursor b hs ht dh dt pub.stack
  have move {root start finish : Cpu} {history post : List Event} (c : EntryInput profile base scope root)
      (run : Cursor base root scope history start VectorBlock.prefix.offset)
      (out : Cursor base root scope post finish Stage.baseMul.start)
      (keeps : KeepsSlice (vectorRun VectorBlock.prefix.code start) finish (regionSlice (frame root) 1176 128)) :
      stackPoint finish 0 = stackPoint start 0 := by
    have pref := (c.runVector .prefix run).2
    have prior : KeepsSlice start (vectorRun VectorBlock.prefix.code start) (regionSlice (frame root) 1176 128) := by
      intro p h
      exact pref p (fun w => regionSlices_disjoint _ 1176 128 1656 64 c.frameValid
        (by decide) (by change _ ≤ 1840; decide) p ⟨h, w⟩)
    exact c.keepsPoint run.regs out.regs 0 (by decide) (prior.trans keeps)
  have gateKey {root out : Cpu} (c : EntryInput profile base scope root)
      (done : DecodeResult base root (decoderChild root) out)
      (dec : decodeCalls (inputBytes root) = some words)
      (mem : (scalarGate (keyGate out)).mem = out.mem)
      (regs : OuterRegisters root (scalarGate (keyGate out))) : KeyAt root (scalarGate (keyGate out)) := by
    have initial : KeyAt root out := ⟨by
      simpa only [stackPoint, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using c.decodedPoint done dec⟩
    refine initial.move ?_
    unfold stackPoint
    rw [regs.stack, done.stack]
    apply Vector.ext
    intro i h
    simp only [pointAt, Vector.getElem_ofFn, mem]
  have kl := (gateKey a dl decoded (lscalar.trans lmem) leftGate.regs).move
    (move a leftGate sl (mh.trans redL))
  have kr := (gateKey b dr decodedR (rscalar.trans rmem) rightGate.regs).move
    (move b rightGate sr (mt.trans redR))
  refine ⟨_, _, _, sl, sr, kl, kr, digestL, digestR, ?_⟩
  simp only [List.length_append]
  change front.length + 2 + 10 + 8 + eh.length + er.length ≤ _
  change er.length = reduceCount at reduceCost
  rw [reduceCost]
  unfold prefixBound decodeBound
  omega

end Crypto.Ed25519.Verify.X86_64
