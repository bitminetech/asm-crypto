import Proofs.Ed25519Sign.RISCV64ChallengeStage
import Proofs.Ed25519Sign.RISCV64RootSum

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Ed25519.ScalarMul (rfcMontgomery rfcMontgomery_value)
open Crypto.Ed25519.ScalarAdd (order rfcAdd)
open Crypto.HMACSHA256 (regionSlice)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev signatureScalar (seed : Vector UInt8 32) (message : ByteArray) :=
  rfcAdd (nonce seed message)
    (rfcMontgomery (rfcMontgomery (expandedScalar seed) (signingChallenge seed message)) montgomeryR2)

structure ScalarInputs (base : Addr) (root : CPU) (scope : BorrowScope) where
  multiply : ScalarMultiply.Input base root scope
  add : ScalarAddition.Input base root scope

theorem FrameBytes.productKept {base root scope before out off n} {bytes : Vector UInt8 n}
    (value : FrameBytes root before off bytes) (slot : ScalarMultiply.Slot) (layout : RootLayout base root scope)
    (fit : off + n ≤ 1952)
    (memory : ∀ p, scope.protected p → ¬ScalarMultiply.written slot root p → out.mem.read8 p = before.mem.read8 p)
    (output : off + n ≤ slot.output ∨ slot.output + 32 ≤ off) (scratch : off + n ≤ 1328 ∨ 1360 ≤ off) :
    FrameBytes root out off bytes := by
  apply value.kept layout fit memory
  intro p src written
  rcases written with a | b
  · exact FrameBytes.apart layout off n _ 32 fit (by cases slot <;> decide) output src a
  · exact FrameBytes.apart layout off n 1328 32 fit (by decide) scratch src b

theorem FrameBytes.sumKept {base root scope before out off n} {bytes : Vector UInt8 n}
    (value : FrameBytes root before off bytes) (layout : RootLayout base root scope) (fit : off + n ≤ 1952)
    (memory : ∀ p, scope.protected p → ¬(ScalarAddition.suffixRegion root).Contains p →
      out.mem.read8 p = before.mem.read8 p) : FrameBytes root out off bytes := by
  apply value.kept layout fit memory
  intro p src written
  exact layout.signatureApart p ⟨Crypto.HMACSHA256.regionSlice_inside (signatureRegion root) 32 32
    layout.wrapper.signature.ram.noWrap (by change 32 + 32 ≤ 64; decide) p written,
    Crypto.HMACSHA256.regionSlice_inside (rootFrame root) off n layout.expand.stack.noWrap fit p src⟩

theorem Saved.productKept {base root scope before out} (value : Saved root before)
    (slot : ScalarMultiply.Slot) (layout : RootLayout base root scope)
    (memory : ∀ p, scope.protected p → ¬ScalarMultiply.written slot root p → out.mem.read8 p = before.mem.read8 p) :
    Saved root out := by
  apply value.kept layout memory
  intro p src written
  rcases written with out | scratch
  · exact FrameBytes.apart layout 1840 104 _ 32 (by decide) (by cases slot <;> decide) (by cases slot <;> decide) src out
  · exact FrameBytes.apart layout 1840 104 1328 32 (by decide) (by decide) (by decide) src scratch

theorem Saved.sumKept {base root scope before out} (value : Saved root before) (layout : RootLayout base root scope)
    (memory : ∀ p, scope.protected p → ¬(ScalarAddition.suffixRegion root).Contains p →
      out.mem.read8 p = before.mem.read8 p) : Saved root out := by
  apply value.kept layout memory
  intro p src written
  exact layout.signatureApart p ⟨Crypto.HMACSHA256.regionSlice_inside (signatureRegion root) 32 32
    layout.wrapper.signature.ram.noWrap (by change 32 + 32 ≤ 64; decide) p written,
    Crypto.HMACSHA256.regionSlice_inside (rootFrame root) 1840 104 layout.expand.stack.noWrap (by change 1840 + 104 ≤ 1952; decide) p src⟩

structure SignatureReady (base : Addr) (root out : CPU) (seed : Vector UInt8 32) (message : ByteArray) : Prop where
  cursor : Cursor base root out 200
  saved : Saved root out
  encodedNonce : FrameBytes root out 1424 (noncePoint seed message)
  scalar : BytesAt out (root.reg 12#5 + 32#64) (signatureScalar seed message)

private theorem reducedDigestBound (prefixBytes message : ByteArray) : ofLE (reducedDigest prefixBytes message) < order := by
  unfold reducedDigest
  rw [reduced_hash]
  exact Nat.mod_lt _ order_positive

theorem pairedScalarValue {base rootA rootB scopeA scopeB} {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    {seedA seedB bytesA bytesB} (preA : ChallengeReady base rootA s seedA bytesA)
    (preB : ChallengeReady base rootB t seedB bytesB)
    (inA : ScalarInputs base rootA scopeA) (inB : ScalarInputs base rootB scopeB)
    (stack : rootA.reg 2#5 = rootB.reg 2#5) (sig : rootA.reg 12#5 = rootB.reg 12#5) :
    ∃ nextA nextB outA outB tail,
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      SignatureReady base rootA outA seedA bytesA ∧ SignatureReady base rootB outB seedB bytesB ∧ StageFacts s t outA outB tail.length 6048 := by
  have productArgs {root out seed bytes} (pre : ChallengeReady base root out seed bytes) :
      ScalarMultiply.Operands .challenge root out (expandedScalar seed) (signingChallenge seed bytes) := by
    refine ⟨pre.scalar, (fun _ => pre.challenge), ?_, (fun _ => reducedDigestBound _ _)⟩
    intro h
    cases h
  obtain ⟨_, _, _, _, front, pathA, pathB, cursorA, cursorB, pA, pB, memA, memB, first⟩ :=
    ScalarMultiply.rootPair left right inA.multiply inB.multiply .challenge stack preA.cursor preB.cursor
      (productArgs preA) (productArgs preB)
  have unscale {root out value} (product : FrameBytes root out 1680 value) :
      ScalarMultiply.Operands .unscale root out value montgomeryR2 := by
    refine ⟨product, ?_, (fun _ => rfl), ?_⟩ <;> intro h <;> cases h
  obtain ⟨_, _, _, _, middle, midA, midB, atA, atB, qA, qB, keptA, keptB, second⟩ :=
    ScalarMultiply.rootPair pathA pathB inA.multiply inB.multiply .unscale stack cursorA cursorB
      (unscale pA) (unscale pB)
  have retain {root before mid out : CPU} {scope off} {bytes : Vector UInt8 32}
      (layout : RootLayout base root scope) (value : FrameBytes root before off bytes)
      (first : ∀ p, scope.protected p → ¬ScalarMultiply.written .challenge root p → mid.mem.read8 p = before.mem.read8 p)
      (second : ∀ p, scope.protected p → ¬ScalarMultiply.written .unscale root p → out.mem.read8 p = mid.mem.read8 p)
      (fit : off + 32 ≤ 1952) (challenge : off + 32 ≤ 1680 ∨ 1712 ≤ off)
      (unscaled : off + 32 ≤ 1488 ∨ 1520 ≤ off) (scratch : off + 32 ≤ 1328 ∨ 1360 ≤ off) :
      FrameBytes root out off bytes :=
    (value.productKept .challenge layout fit first challenge scratch).productKept .unscale layout fit second unscaled scratch
  have addArgs {root out seed bytes}
      (r : FrameBytes root out 1616 (nonce seed bytes))
      (ak : FrameBytes root out 1488
          (rfcMontgomery (rfcMontgomery (expandedScalar seed) (signingChallenge seed bytes)) montgomeryR2)) :
      ScalarAddition.Operands root out (nonce seed bytes)
          (rfcMontgomery (rfcMontgomery (expandedScalar seed) (signingChallenge seed bytes)) montgomeryR2) :=
    ⟨r, ak, reducedDigestBound _ _, by rw [rfcMontgomery_value]; exact ScalarReduce.montgomeryBound _ _⟩
  obtain ⟨nextA, nextB, outA, outB, back, ranA, ranB, endA, endB, sa, sb, frameA, frameB, third⟩ :=
    ScalarAddition.rootPair midA midB inA.add inB.add stack sig atA atB
      (addArgs (retain a.layout preA.nonceBytes memA keptA (by decide) (by decide) (by decide) (by decide)) qA)
      (addArgs (retain b.layout preB.nonceBytes memB keptB (by decide) (by decide) (by decide) (by decide)) qB)
  have ra := (retain a.layout preA.encodedNonce memA keptA (by decide) (by decide) (by decide) (by decide)).sumKept
    a.layout (by decide) frameA
  have rb := (retain b.layout preB.encodedNonce memB keptB (by decide) (by decide) (by decide) (by decide)).sumKept
    b.layout (by decide) frameB
  exact ⟨nextA, nextB, outA, outB, front ++ middle ++ back, by simpa only [List.append_assoc] using ranA,
    by simpa only [List.append_assoc] using ranB, ⟨endA, ((preA.saved.productKept .challenge a.layout memA).productKept .unscale a.layout keptA).sumKept
      a.layout frameA, ra, sa⟩,
    ⟨endB, ((preB.saved.productKept .challenge b.layout memB).productKept .unscale b.layout keptB).sumKept
      b.layout frameB, rb, sb⟩, by simpa only [List.length_append] using (first.append second).append third⟩

#print axioms pairedScalarValue

end Crypto.Ed25519.Sign.RISCV64
