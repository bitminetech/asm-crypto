import Proofs.Ed25519Sign.ARM64RootValues

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.Ed25519SignRFC (Scalar encodeMultiple)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)

def secretScalar (seed : Scalar) : Scalar := (Crypto.Reference.Ed25519ExpandRFC.reference seed).1
def noncePrefix (seed : Scalar) : ByteArray := ⟨(Crypto.Reference.Ed25519ExpandRFC.reference seed).2.toArray⟩

def nonceDigest (seed : Scalar) (message : ByteArray) : Vector UInt8 64 :=
  (Crypto.Reference.Ed25519HashRFC.reference (noncePrefix seed) message).2

def nonceScalar (seed : Scalar) (message : ByteArray) : Scalar :=
  Crypto.Ed25519.ScalarReduce.reference (nonceDigest seed message)

def noncePoint (seed : Scalar) (message : ByteArray) : Scalar :=
  encodeMultiple (nonceScalar seed message)

def publicPoint (seed : Scalar) : Scalar := encodeMultiple (secretScalar seed)

def challengeDigest (seed : Scalar) (message : ByteArray) : Vector UInt8 64 :=
  (Crypto.Reference.Ed25519HashRFC.reference ⟨(noncePoint seed message ++ publicPoint seed).toArray⟩ message).2

def challengeScalar (seed : Scalar) (message : ByteArray) : Scalar :=
  Crypto.Ed25519.ScalarReduce.reference (challengeDigest seed message)

attribute [local irreducible] Crypto.Reference.Ed25519ExpandRFC.reference Crypto.Reference.Ed25519HashRFC.reference encodeMultiple

structure NoncePrepared {profile base scope initial} (caller : RootInput profile base scope initial)
    (s : State) : Prop where
  cursor : RootCursor base scope initial s (stageStart .nonceMultiply)
  scalar : localBlock s 0 = secretScalar caller.seed
  publicKey : localBlock s 96 = publicPoint caller.seed
  nonce : localBlock s 256 = nonceScalar caller.seed caller.message.bytes

set_option maxHeartbeats 1600000 in
private theorem prepareNonce {profile base scope initial start mid out}
    {caller : RootInput profile base scope initial} (entry : Expanded caller.toEntryInput start)
    (point : PointResult (base := base) (scope := scope) (initial := initial) (s := start) (out := mid) .publicKey)
    (hashed : HashReductionResult (base := base) (scope := scope) (initial := initial) (s := mid) (out := out)
      .nonce (noncePrefix caller.seed) caller.message.bytes) :
    NoncePrepared caller out := by
  have initialCursor := RootCursor.afterExpansion caller entry
  have scalar := point_keepsBlock initialCursor point caller.owned.stack 0 (by decide) (by decide) (by decide)
  have scalar' := hashReduction_keepsBlock point.cursor hashed caller.owned.stack 0 (by decide) (by decide) (by decide)
  have pub := hashReduction_keepsBlock point.cursor hashed caller.owned.stack 96 (by decide) (by decide) (by decide)
  have pointValue : localBlock mid 96 = publicPoint caller.seed := by
    change localBlock mid 96 = encodeMultiple (secretScalar caller.seed)
    have value : localBlock mid 96 = encodeMultiple (localBlock start 0) := point.value
    rw [localBlock_zero, entry.scalar] at value
    exact value
  refine ⟨hashed.cursor, ?_, pub.trans pointValue, hashed.value⟩
  exact scalar'.trans (scalar.trans ((localBlock_zero start).trans entry.scalar))

def pointCost : Nat := 847705 + (Crypto.Ed25519.PointEncode.ARM64.instructionBound + 3)
def hashCost (slot : HashSlot) (bytes : Nat) : Nat :=
  (stageSetup slot.stage).length + 1 + (18000 * bytes + 1221171) + 756

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem nonce_pair {profile base scopeL scopeR initialL initialR s t}
    {left : RootInput profile base scopeL initialL} {right : RootInput profile base scopeR initialR}
    (entryL : Expanded left.toEntryInput s) (entryR : Expanded right.toEntryInput t)
    (stack : s.sp = t.sp) (messagePointer : initialL.readReg64 .x1 = initialR.readReg64 .x1)
    (offset : left.message.offset = right.message.offset)
    (count : left.message.bytes.size = right.message.bytes.size)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ pointCost + hashCost .nonce left.message.bytes.size ∧
      NoncePrepared left outL ∧ NoncePrepared right outR ∧ NativeABIFields s outL ∧ NativeABIFields t outR := by
  have qL := RootCursor.afterExpansion left entryL
  have qR := RootCursor.afterExpansion right entryR
  obtain ⟨midL, midR, point, schedPL, schedPR, boundP, resultPL, resultPR⟩ :=
    point_pair (slot := .publicKey) left right qL qR stack envL envR tick
  have pfxL : localBlock midL 32 = (Crypto.Reference.Ed25519ExpandRFC.reference left.seed).2 :=
    (point_keepsBlock qL resultPL left.owned.stack 32 (by decide) (by decide) (by decide)).trans entryL.noncePrefix
  have pfxR : localBlock midR 32 = (Crypto.Reference.Ed25519ExpandRFC.reference right.seed).2 :=
    (point_keepsBlock qR resultPR right.owned.stack 32 (by decide) (by decide) (by decide)).trans entryR.noncePrefix
  have width (seed : Scalar) : (noncePrefix seed).size = 8 * HashSlot.nonce.words := by
    simp only [noncePrefix, ByteArray.size, Vector.size_toArray, HashSlot.words]
  obtain ⟨outL, outR, hashed, schedHL, schedHR, boundH, valueHL, valueHR⟩ :=
    hash_reduce_pair (slot := .nonce) left right resultPL.cursor resultPR.cursor
      (resultPL.stack.trans (stack.trans resultPR.stack.symm)) messagePointer offset count
      (noncePrefix left.seed) (noncePrefix right.seed) (width left.seed) (width right.seed)
      (noncePrefixAt midL _ pfxL) (noncePrefixAt midR _ pfxR)
      envL envR (tick + point.length)
  exact ⟨outL, outR, point ++ hashed, fun fpcr => (schedPL fpcr).append (schedHL fpcr),
    fun fpcr => (schedPR fpcr).append (schedHR fpcr), by rw [List.length_append]; exact Nat.add_le_add boundP boundH,
    prepareNonce entryL resultPL valueHL, prepareNonce entryR resultPR valueHR,
    platformCompose resultPL.platform valueHL.platform, platformCompose resultPR.platform valueHR.platform⟩

#print axioms nonce_pair

end Crypto.Ed25519.Sign.ARM64
