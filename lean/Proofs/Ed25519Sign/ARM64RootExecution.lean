import Proofs.Ed25519Sign.ARM64RootCombine

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)

structure SamePublic {profile base scopeL scopeR s t}
    (left : RootInput profile base scopeL s) (right : RootInput profile base scopeR t) : Prop where
  stack : s.sp = t.sp
  seed : s.readReg64 .x0 = t.readReg64 .x0
  message : s.readReg64 .x1 = t.readReg64 .x1
  output : s.readReg64 .x2 = t.readReg64 .x2
  link : s.readReg64 .lr = t.readReg64 .lr
  offset : left.message.offset = right.message.offset
  count : left.message.bytes.size = right.message.bytes.size

def workBound (bytes : Nat) : Nat :=
  35407 + (pointCost + hashCost .nonce bytes) + (pointCost + hashCost .challenge bytes) + combineCost

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem root_pair {profile base scopeL scopeR initialL initialR}
    (left : RootInput profile base scopeL initialL) (right : RootInput profile base scopeR initialR)
    (same : SamePublic left right)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ expandedL expandedR outL outR events,
      (∀ fpcr, Schedule envL tick ⟨initialL, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨initialR, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ workBound left.message.bytes.size ∧
      Expanded left.toEntryInput expandedL ∧ Expanded right.toEntryInput expandedR ∧
      NativeSignature left outL ∧ NativeSignature right outR ∧
      NativeABIFields initialL outL ∧ NativeABIFields initialR outR := by
  obtain ⟨expandedL, expandedR, expanding, runEL, runER, boundE, exL, exR⟩ :=
    enter_expand_pair left.toEntryInput right.toEntryInput same.stack same.seed envL envR tick
  have sameStack (s t : State) (l : s.sp = initialL.sp - 576#64) (r : t.sp = initialR.sp - 576#64) :
      s.sp = t.sp := l.trans ((congrArg (· - 576#64) same.stack).trans r.symm)
  obtain ⟨nonceL, nonceR, generating, runNL, runNR, boundN, nL, nR, platformNL, platformNR⟩ :=
    nonce_pair exL exR (sameStack _ _ exL.sp exR.sp) same.message same.offset same.count
      envL envR (tick + expanding.length)
  obtain ⟨challengeL, challengeR, challenging, runHL, runHR, boundH, hL, hR, platformHL, platformHR⟩ :=
    challenge_pair nL nR (sameStack _ _ nL.cursor.sp nR.cursor.sp) same.message same.offset same.count
      envL envR (tick + (expanding ++ generating).length)
  obtain ⟨outL, outR, combining, runCL, runCR, boundC, resultL, resultR, platformCL, platformCR⟩ :=
    combine_pair hL hR (sameStack _ _ hL.cursor.sp hR.cursor.sp) same.output same.link
      envL envR (tick + ((expanding ++ generating) ++ challenging).length)
  refine ⟨expandedL, expandedR, outL, outR, ((expanding ++ generating) ++ challenging) ++ combining,
    ?_, ?_, ?_, exL, exR, resultL, resultR,
    platformCompose (platformCompose (platformCompose exL.platform platformNL) platformHL) platformCL,
    platformCompose (platformCompose (platformCompose exR.platform platformNR) platformHR) platformCR⟩
  · exact fun fpcr => (((runEL fpcr).append (runNL fpcr)).append (runHL fpcr)).append (runCL fpcr)
  · exact fun fpcr => (((runER fpcr).append (runNR fpcr)).append (runHR fpcr)).append (runCR fpcr)
  · simpa only [workBound, List.length_append] using Nat.add_le_add (Nat.add_le_add (Nat.add_le_add boundE boundN) boundH) boundC

#print axioms root_pair

end Crypto.Ed25519.Sign.ARM64
