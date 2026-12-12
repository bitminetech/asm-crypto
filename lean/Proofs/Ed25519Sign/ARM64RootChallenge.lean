import Proofs.Ed25519Sign.ARM64RootNonce

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.Ed25519SignRFC (Scalar encodeMultiple)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)

def challengePrefix (seed : Scalar) (message : ByteArray) : ByteArray :=
  ⟨(noncePoint seed message ++ publicPoint seed).toArray⟩

attribute [local irreducible] Crypto.Reference.Ed25519HashRFC.reference
  Crypto.Reference.Ed25519ExpandRFC.reference Crypto.Reference.Ed25519SignRFC.encodeMultiple

structure ChallengePrepared {profile base scope initial} (caller : RootInput profile base scope initial)
    (s : State) : Prop where
  cursor : RootCursor base scope initial s (stageStart .challengeMultiply)
  scalar : localBlock s 0 = secretScalar caller.seed
  point : localBlock s 64 = noncePoint caller.seed caller.message.bytes
  nonce : localBlock s 256 = nonceScalar caller.seed caller.message.bytes
  challenge : localBlock s 288 = challengeScalar caller.seed caller.message.bytes

private theorem encodedNonce {profile base scope initial start mid}
    {caller : RootInput profile base scope initial} (q : NoncePrepared caller start)
    (point : PointResult (base := base) (scope := scope) (initial := initial) (s := start) (out := mid) .nonce) :
    localBlock mid 64 = noncePoint caller.seed caller.message.bytes := by
  change localBlock mid 64 = encodeMultiple (nonceScalar caller.seed caller.message.bytes)
  have value : localBlock mid 64 = encodeMultiple (localBlock start 256) := point.value
  rw [q.nonce] at value
  exact value

private theorem prepareChallenge {profile base scope initial start mid out}
    {caller : RootInput profile base scope initial} (q : NoncePrepared caller start)
    (point : PointResult (base := base) (scope := scope) (initial := initial) (s := start) (out := mid) .nonce)
    (hashed : HashReductionResult (base := base) (scope := scope) (initial := initial) (s := mid) (out := out)
      .challenge (challengePrefix caller.seed caller.message.bytes) caller.message.bytes) :
    ChallengePrepared caller out := by
  have scalar :=
    (hashReduction_keepsBlock point.cursor hashed caller.owned.stack 0 (by decide) (by decide) (by decide)).trans
      ((point_keepsBlock q.cursor point caller.owned.stack 0 (by decide) (by decide) (by decide)).trans q.scalar)
  have nonce :=
    (hashReduction_keepsBlock point.cursor hashed caller.owned.stack 256 (by decide) (by decide) (by decide)).trans
      ((point_keepsBlock q.cursor point caller.owned.stack 256 (by decide) (by decide) (by decide)).trans q.nonce)
  have r := hashReduction_keepsBlock point.cursor hashed caller.owned.stack 64 (by decide) (by decide) (by decide)
  exact ⟨hashed.cursor, scalar, r.trans (encodedNonce q point), nonce, hashed.value⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem challenge_pair {profile base scopeL scopeR initialL initialR s t}
    {left : RootInput profile base scopeL initialL} {right : RootInput profile base scopeR initialR}
    (qL : NoncePrepared left s) (qR : NoncePrepared right t)
    (stack : s.sp = t.sp) (messagePointer : initialL.readReg64 .x1 = initialR.readReg64 .x1)
    (offset : left.message.offset = right.message.offset)
    (count : left.message.bytes.size = right.message.bytes.size)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ pointCost + hashCost .challenge left.message.bytes.size ∧
      ChallengePrepared left outL ∧ ChallengePrepared right outR ∧ NativeABIFields s outL ∧ NativeABIFields t outR := by
  obtain ⟨midL, midR, point, schedPL, schedPR, boundP, resultPL, resultPR⟩ :=
    point_pair (slot := .nonce) left right qL.cursor qR.cursor stack envL envR tick
  have pubL := (point_keepsBlock qL.cursor resultPL left.owned.stack 96 (by decide) (by decide) (by decide)).trans qL.publicKey
  have pubR := (point_keepsBlock qR.cursor resultPR right.owned.stack 96 (by decide) (by decide) (by decide)).trans qR.publicKey
  have width (seed : Scalar) (message : ByteArray) :
      (challengePrefix seed message).size = 8 * HashSlot.challenge.words := by
    simp only [challengePrefix, ByteArray.size, Vector.size_toArray, HashSlot.words]
  obtain ⟨outL, outR, hashed, schedHL, schedHR, boundH, valueHL, valueHR⟩ :=
    hash_reduce_pair (slot := .challenge) left right resultPL.cursor resultPR.cursor
      (resultPL.stack.trans (stack.trans resultPR.stack.symm)) messagePointer offset count
      (challengePrefix left.seed left.message.bytes) (challengePrefix right.seed right.message.bytes)
      (width left.seed left.message.bytes) (width right.seed right.message.bytes)
      (challengePrefixAt midL _ _ (encodedNonce qL resultPL) pubL)
      (challengePrefixAt midR _ _ (encodedNonce qR resultPR) pubR) envL envR (tick + point.length)
  exact ⟨outL, outR, point ++ hashed, fun fpcr => (schedPL fpcr).append (schedHL fpcr),
    fun fpcr => (schedPR fpcr).append (schedHR fpcr), by rw [List.length_append]; exact Nat.add_le_add boundP boundH,
    prepareChallenge qL resultPL valueHL, prepareChallenge qR resultPR valueHR,
    platformCompose resultPL.platform valueHL.platform, platformCompose resultPR.platform valueHR.platform⟩

#print axioms challenge_pair

end Crypto.Ed25519.Sign.ARM64
