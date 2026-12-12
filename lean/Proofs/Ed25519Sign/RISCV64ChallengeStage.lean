import Proofs.Ed25519Sign.RISCV64SigningStages

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Reference.Ed25519SignRFC (encodeMultiple)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure ChallengeReady (base : Addr) (root out : CPU) (seed : Vector UInt8 32) (message : ByteArray) : Prop where
  cursor : Cursor base root out 160
  saved : Saved root out
  scalar : FrameBytes root out 1360 (expandedScalar seed)
  nonceBytes : FrameBytes root out 1616 (nonce seed message)
  encodedNonce : FrameBytes root out 1424 (noncePoint seed message)
  challenge : FrameBytes root out 1648 (signingChallenge seed message)

theorem pairedChallenge {base rootA rootB scopeA scopeB} {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (pointA : PointInputs base rootA scopeA) (pointB : PointInputs base rootB scopeB)
    (hashA : HashInputs base rootA scopeA) (hashB : HashInputs base rootB scopeB)
    {seedA seedB} (preA : NonceReady base rootA s seedA hashA.hash.message.bytes)
    (preB : NonceReady base rootB t seedB hashB.hash.message.bytes)
    (stack : rootA.reg 2#5 = rootB.reg 2#5) (message : rootA.reg 11#5 = rootB.reg 11#5)
    (offset : hashA.hash.message.offset = hashB.hash.message.offset)
    (count : hashA.hash.message.bytes.size = hashB.hash.message.bytes.size) :
    ∃ nextA nextB outA outB tail,
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      ChallengeReady base rootA outA seedA hashA.hash.message.bytes ∧
      ChallengeReady base rootB outB seedB hashB.hash.message.bytes ∧
      StageFacts s t outA outB tail.length (20000 * hashA.hash.message.bytes.size + 3000000) := by
  obtain ⟨_, _, _, _, front, pathA, pathB, cursorA, cursorB, rA, rB, writesA, writesB, first⟩ :=
    pairedPoint left right pointA.multiply pointB.multiply pointA.encode pointB.encode
      .nonce stack preA.cursor preB.cursor preA.nonceBytes preB.nonceBytes
  let prefixA := noncePoint seedA hashA.hash.message.bytes ++ publicKey seedA
  let prefixB := noncePoint seedB hashB.hash.message.bytes ++ publicKey seedB
  let argA := Digest.Arguments.ofFrame (slot := .challenge) prefixA
    (rA.concat (preA.publicBytes.pointKept .nonce a.layout (by decide) writesA (by decide) (by decide) (by decide)))
  let argB := Digest.Arguments.ofFrame (slot := .challenge) prefixB
    (rB.concat (preB.publicBytes.pointKept .nonce b.layout (by decide) writesB (by decide) (by decide) (by decide)))
  obtain ⟨nextA, nextB, outA, outB, back, ranA, ranB, endA, endB, _, _, kA, kB, memA, memB, second⟩ :=
    pairedHashReduce pathA pathB hashA.hash hashB.hash hashA.reduce hashB.reduce .challenge
      stack message offset count cursorA cursorB argA argB
  have preserve {root before mid out scope seed bytes}
      (layout : RootLayout base root scope) (pre : NonceReady base root before seed bytes)
      (pointMem : ∀ p, scope.protected p → ¬pointWrites .nonce root p → mid.mem.read8 p = before.mem.read8 p)
      (hashMem : ∀ p, scope.protected p → ¬digestWrites .challenge root p → out.mem.read8 p = mid.mem.read8 p)
      (pointBytes : FrameBytes root mid 1424 (noncePoint seed bytes))
      (result : FrameBytes root out 1648 (signingChallenge seed bytes))
      (cursor : Cursor base root out 160) : ChallengeReady base root out seed bytes :=
    ⟨cursor, (pre.saved.pointKept .nonce layout pointMem).digestKept .challenge layout hashMem,
      (pre.scalar.pointKept .nonce layout (by decide) pointMem (by decide) (by decide) (by decide)).digestKept
        .challenge layout (by decide) hashMem (by decide) (by decide) (by decide),
      (pre.nonceBytes.pointKept .nonce layout (by decide) pointMem (by decide) (by decide) (by decide)).digestKept
        .challenge layout (by decide) hashMem (by decide) (by decide) (by decide),
      pointBytes.digestKept .challenge layout (by decide) hashMem (by decide) (by decide) (by decide), result⟩
  refine ⟨nextA, nextB, outA, outB, front ++ back, by simpa only [List.append_assoc] using ranA,
    by simpa only [List.append_assoc] using ranB,
    preserve a.layout preA writesA memA rA kA endA, preserve b.layout preB writesB memB rB kB endB, ?_⟩
  simpa only [List.length_append, Nat.add_left_comm 1600000, Nat.add_assoc] using first.append second

#print axioms pairedChallenge

end Crypto.Ed25519.Sign.RISCV64
