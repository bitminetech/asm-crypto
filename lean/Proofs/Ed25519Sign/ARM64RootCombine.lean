import Proofs.Ed25519Sign.ARM64RootChallenge
import Proofs.Ed25519Sign.ARM64RootFinish

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.Ed25519SignRFC (Scalar)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def rawProduct (seed : Scalar) (message : ByteArray) : Scalar :=
  Crypto.Ed25519.ScalarMul.rfcMontgomery (secretScalar seed) (challengeScalar seed message)

def canonicalProduct (seed : Scalar) (message : ByteArray) : Scalar :=
  Crypto.Ed25519.ScalarMul.rfcMontgomery (rawProduct seed message) montgomeryR2

def signatureScalar (seed : Scalar) (message : ByteArray) : Scalar :=
  Crypto.Ed25519.ScalarAdd.rfcAdd (nonceScalar seed message) (canonicalProduct seed message)

private theorem challengeBound {profile base scope initial s} {c : RootInput profile base scope initial}
    (q : ChallengePrepared c s) :
    (readLimbs s.mem (s.sp + 288#64)).value < Crypto.Ed25519.ScalarAdd.order := by
  apply Scalar.block_bound q.challenge
  unfold challengeScalar
  rw [reduced_hash]
  exact Nat.mod_lt _ (by decide)

structure SignaturePrepared {profile base scope initial} (c : RootInput profile base scope initial)
    (s : State) : Prop where
  finishing : Finishing c s
  point : localBlock s 64 = noncePoint c.seed c.message.bytes
  nonce : localBlock s 256 = nonceScalar c.seed c.message.bytes
  scalar : localBlock s 128 = canonicalProduct c.seed c.message.bytes

private theorem prepareSignature {profile base scope initial s mid out}
    {c : RootInput profile base scope initial} (q : ChallengePrepared c s)
    (mul : ProductResult (base := base) (scope := scope) (initial := initial) (s := s) (out := mid) .challenge)
    (unscale : ProductResult (base := base) (scope := scope) (initial := initial) (s := mid) (out := out) .unscale) :
    SignaturePrepared c out := by
  have lhs : localBlock mid 320 = rawProduct c.seed c.message.bytes := by
    have v : localBlock mid 320 =
        Crypto.Ed25519.ScalarMul.rfcMontgomery (localBlock s 0) (localBlock s 288) := mul.value
    rw [v, q.scalar, q.challenge]
    rfl
  have rhs := (Scalar.pool_bytes (RootCursor.reductionImages c mul.cursor)).2
  have product : localBlock out 128 = canonicalProduct c.seed c.message.bytes := by
    have v : localBlock out 128 = Crypto.Ed25519.ScalarMul.rfcMontgomery
        (localBlock mid 320) (blockAt mid.mem (base + 5912#64 + 72#64)) := unscale.value
    rw [v, lhs, rhs]
    rfl
  have point := (product_keepsBlock mul.cursor unscale c.owned.stack 64 (by decide) (by decide)).trans
    ((product_keepsBlock q.cursor mul c.owned.stack 64 (by decide) (by decide)).trans q.point)
  have nonce := (product_keepsBlock mul.cursor unscale c.owned.stack 256 (by decide) (by decide)).trans
    ((product_keepsBlock q.cursor mul c.owned.stack 256 (by decide) (by decide)).trans q.nonce)
  have nonceBound : (readLimbs out.mem (out.sp + 256#64)).value < Crypto.Ed25519.ScalarAdd.order := by
    apply Scalar.block_bound nonce
    unfold nonceScalar
    rw [reduced_hash]
    exact Nat.mod_lt _ (by decide)
  have productBound : (readLimbs out.mem (out.sp + 128#64)).value < Crypto.Ed25519.ScalarAdd.order :=
    Scalar.block_bound product (Crypto.Ed25519.ScalarMul.rfcMontgomery_reduced _ _)
  have words (i : Fin 12) : out.mem.read64 (out.sp + 480#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val) := by
    rw [unscale.cursor.sp, show initial.sp - 576#64 + 480#64 = initial.sp - 96#64 by bv_omega]
    exact unscale.cursor.saves i
  exact ⟨⟨unscale.cursor, nonceBound, productBound, words⟩, point, nonce, product⟩

structure NativeSignature {profile base scope initial} (c : RootInput profile base scope initial) (out : State) : Prop where
  abi : Crypto.Ed25519.PublicKey.ARM64.PublicKeyABI initial out
  value : ((out.readReg64 .x0).toNat,
    blockAt out.mem (initial.readReg64 .x2) ++ blockAt out.mem (initial.readReg64 .x2 + 32#64)) =
      Crypto.Reference.Ed25519SignRFC.reference c.seed c.message.bytes
  frame : ∀ p, scope.protected p → ¬(localFrame initial.sp).Contains p →
    ¬(⟨initial.readReg64 .x2, 64⟩ : Region).Contains p → out.mem.cells p = initial.mem.cells p

attribute [local irreducible] Crypto.Reference.Ed25519SignRFC.reference
  Crypto.Reference.Ed25519ExpandRFC.reference Crypto.Reference.Ed25519HashRFC.reference
  Crypto.Reference.Ed25519SignRFC.encodeMultiple Crypto.Ed25519.ScalarMul.rfcMontgomery

set_option maxHeartbeats 1400000 in
private theorem nativeSignature {profile base scope initial s out} {c : RootInput profile base scope initial}
    (q : SignaturePrepared c s) (done : Finished c s out) : NativeSignature c out := by
  have r : blockAt out.mem (initial.readReg64 .x2) = noncePoint c.seed c.message.bytes := done.point.trans q.point
  have a : blockAt out.mem (initial.readReg64 .x2 + 32#64) = signatureScalar c.seed c.message.bytes := by
    have v : blockAt out.mem (initial.readReg64 .x2 + 32#64) =
        Crypto.Ed25519.ScalarAdd.rfcAdd (localBlock s 256) (localBlock s 128) := done.scalar
    rw [v, q.nonce, q.scalar]
    rfl
  refine ⟨done.abi, ?_, done.frame⟩
  rw [r, a, done.abi.status]
  exact signature_composition c.seed c.message.bytes

def combineCost : Nat := (stageSetup .challengeMultiply).length + 225 + ((stageSetup .unscale).length + 225) + 45

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem combine_pair {profile base scopeL scopeR initialL initialR s t}
    {left : RootInput profile base scopeL initialL} {right : RootInput profile base scopeR initialR}
    (qL : ChallengePrepared left s) (qR : ChallengePrepared right t)
    (stack : s.sp = t.sp) (signature : initialL.readReg64 .x2 = initialR.readReg64 .x2)
    (link : initialL.readReg64 .lr = initialR.readReg64 .lr)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ combineCost ∧
      NativeSignature left outL ∧ NativeSignature right outR ∧ NativeABIFields s outL ∧ NativeABIFields t outR := by
  obtain ⟨midL, midR, multiply, schedML, schedMR, boundM, resultML, resultMR⟩ :=
    product_pair (kind := .challenge) left right qL.cursor qR.cursor stack signature
      (fun _ => challengeBound qL) (fun _ => challengeBound qR) envL envR tick
  obtain ⟨preL, preR, unscale, schedUL, schedUR, boundU, resultUL, resultUR⟩ :=
    product_pair (kind := .unscale) left right resultML.cursor resultMR.cursor
      (resultML.stack.trans (stack.trans resultMR.stack.symm)) signature
      (fun impossible => Scalar.Product.noConfusion impossible)
      (fun impossible => Scalar.Product.noConfusion impossible) envL envR (tick + multiply.length)
  have aL := prepareSignature qL resultML resultUL
  have aR := prepareSignature qR resultMR resultUR
  have spL := resultUL.stack.trans resultML.stack
  have spR := resultUR.stack.trans resultMR.stack
  obtain ⟨outL, outR, finish, schedFL, schedFR, boundF, resultFL, resultFR⟩ :=
    finish_pair aL.finishing aR.finishing (spL.trans (stack.trans spR.symm)) signature link
      envL envR (tick + multiply.length + unscale.length)
  refine ⟨outL, outR, (multiply ++ unscale) ++ finish, ?_, ?_, ?_,
    nativeSignature aL resultFL, nativeSignature aR resultFR,
    platformCompose (platformCompose resultML.platform resultUL.platform) resultFL.platform,
    platformCompose (platformCompose resultMR.platform resultUR.platform) resultFR.platform⟩
  · intro fpcr
    exact ((schedML fpcr).append (schedUL fpcr)).append (by simpa only [List.length_append, Nat.add_assoc] using schedFL fpcr)
  · intro fpcr
    exact ((schedMR fpcr).append (schedUR fpcr)).append (by simpa only [List.length_append, Nat.add_assoc] using schedFR fpcr)
  · simp only [combineCost, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add boundM boundU) boundF

#print axioms combine_pair

end Crypto.Ed25519.Sign.ARM64
