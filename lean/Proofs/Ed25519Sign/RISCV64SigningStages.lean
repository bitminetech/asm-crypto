import Proofs.Ed25519Sign.RISCV64RootExpand
import Proofs.Ed25519Sign.RISCV64PointValue
import Proofs.Ed25519Sign.RISCV64DigestValue

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Reference
open Crypto.Reference.Ed25519SignRFC (encodeMultiple)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev expandedScalar (seed : Vector UInt8 32) := (Ed25519ExpandRFC.reference seed).1
abbrev expandedPrefix (seed : Vector UInt8 32) := (Ed25519ExpandRFC.reference seed).2
abbrev reducedDigest (prefixBytes message : ByteArray) :=
  ScalarReduce.reference (Ed25519HashRFC.reference prefixBytes message).2
abbrev nonce (seed : Vector UInt8 32) (message : ByteArray) :=
  reducedDigest ⟨(expandedPrefix seed).toArray⟩ message
abbrev publicKey (seed : Vector UInt8 32) := encodeMultiple (expandedScalar seed)
abbrev noncePoint (seed : Vector UInt8 32) (message : ByteArray) := encodeMultiple (nonce seed message)
abbrev signingChallenge (seed : Vector UInt8 32) (message : ByteArray) :=
  reducedDigest ⟨((noncePoint seed message) ++ publicKey seed).toArray⟩ message

structure PointInputs (base : Addr) (root : CPU) (scope : BorrowScope) where
  multiply : Multiply.Input base root scope
  encode : Encode.Input base root scope

structure HashInputs (base : Addr) (root : CPU) (scope : BorrowScope) where
  hash : Digest.Input base root scope
  reduce : Reduce.Input base root scope

theorem FrameBytes.pointKept {base root scope before out off n} {bytes : Vector UInt8 n}
    (value : FrameBytes root before off bytes) (slot : Multiply.Slot) (layout : RootLayout base root scope)
    (fit : off + n ≤ 1952)
    (memory : ∀ p, scope.protected p → ¬pointWrites slot root p → out.mem.read8 p = before.mem.read8 p)
    (scratch : off + n ≤ 112 ∨ 1360 ≤ off) (point : off + n ≤ 1712 ∨ 1840 ≤ off)
    (encoded : off + n ≤ 1360 + (encodeSlot slot).output ∨ 1360 + (encodeSlot slot).output + 32 ≤ off) :
    FrameBytes root out off bytes := by
  apply value.kept layout fit memory
  intro p src written
  rcases written with a | b | c
  · exact FrameBytes.apart layout off n 112 1248 fit (by decide) scratch src a
  · exact FrameBytes.apart layout off n 1712 128 fit (by decide) point src b
  · exact FrameBytes.apart layout off n _ 32 fit (by cases slot <;> decide) encoded src c

theorem FrameBytes.digestKept {base root scope before out off n} {bytes : Vector UInt8 n}
    (value : FrameBytes root before off bytes) (slot : Digest.Slot) (layout : RootLayout base root scope)
    (fit : off + n ≤ 1952)
    (memory : ∀ p, scope.protected p → ¬digestWrites slot root p → out.mem.read8 p = before.mem.read8 p)
    (scratch : off + n ≤ 80 ∨ 1360 ≤ off)
    (digest : off + n ≤ 1360 + slot.output ∨ 1360 + slot.output + 64 ≤ off)
    (reduced : off + n ≤ (reduceSlot slot).output ∨ (reduceSlot slot).output + 32 ≤ off) :
    FrameBytes root out off bytes := by
  apply value.kept layout fit memory
  intro p src written
  rcases written with a | b | c
  · exact FrameBytes.apart layout off n 80 1280 fit (by decide) scratch src a
  · exact FrameBytes.apart layout off n _ 64 fit (by cases slot <;> decide) digest src b
  · exact FrameBytes.apart layout off n _ 32 fit (by cases slot <;> decide) reduced src c

theorem FrameBytes.concat {root s offset n m} {left : Vector UInt8 n} {right : Vector UInt8 m}
    (first : FrameBytes root s offset left) (second : FrameBytes root s (offset + n) right) :
    FrameBytes root s offset (left ++ right) := by
  intro i
  by_cases h : i.val < n
  · rw [Vector.getElem_append_left h]
    exact first ⟨i.val, h⟩
  · have hr : i.val - n < m := by have := i.isLt; omega
    rw [Vector.getElem_append_right i.isLt (by omega : n ≤ i.val)]
    have x := second ⟨i.val - n, hr⟩
    change s.mem.read8 (frameBase root + BitVec.ofNat 64 (offset + n) + BitVec.ofNat 64 (i.val - n)) = _ at x
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i.val - n) = i.val by omega] at x
    simpa only [BitVec.add_assoc] using x

theorem Saved.kept {base root scope before out} (value : Saved root before)
    (layout : RootLayout base root scope) {written : Addr → Prop}
    (memory : ∀ p, scope.protected p → ¬written p → out.mem.read8 p = before.mem.read8 p)
    (apart : ∀ p, (regionSlice (rootFrame root) 1840 104).Contains p → ¬written p) :
    Saved root out := fun i =>
  (readSaved layout before out (fun p hit => memory p
    (.inr (layout.expand.inside (by decide : 1840 + 104 ≤ 1952) hit)) (apart p hit)) i).trans (value i)

theorem Saved.pointKept {base root scope before out} (value : Saved root before) (slot : Multiply.Slot)
    (layout : RootLayout base root scope)
    (memory : ∀ p, scope.protected p → ¬pointWrites slot root p → out.mem.read8 p = before.mem.read8 p) :
    Saved root out := by
  apply value.kept layout memory
  intro p src written
  rcases written with a | b | c
  · exact FrameBytes.apart layout 1840 104 112 1248 (by decide) (by decide) (by decide) src a
  · exact FrameBytes.apart layout 1840 104 1712 128 (by decide) (by decide) (by decide) src b
  · exact FrameBytes.apart layout 1840 104 _ 32 (by decide) (by cases slot <;> decide) (by cases slot <;> decide) src c

theorem Saved.digestKept {base root scope before out} (value : Saved root before) (slot : Digest.Slot)
    (layout : RootLayout base root scope)
    (memory : ∀ p, scope.protected p → ¬digestWrites slot root p → out.mem.read8 p = before.mem.read8 p) :
    Saved root out := by
  apply value.kept layout memory
  intro p src written
  rcases written with a | b | c
  · exact FrameBytes.apart layout 1840 104 80 1280 (by decide) (by decide) (by decide) src a
  · exact FrameBytes.apart layout 1840 104 _ 64 (by decide) (by cases slot <;> decide) (by cases slot <;> decide) src b
  · exact FrameBytes.apart layout 1840 104 _ 32 (by decide) (by cases slot <;> decide) (by cases slot <;> decide) src c

structure NonceReady (base : Addr) (root out : CPU) (seed : Vector UInt8 32) (message : ByteArray) : Prop where
  cursor : Cursor base root out 114
  saved : Saved root out
  scalar : FrameBytes root out 1360 (expandedScalar seed)
  publicBytes : FrameBytes root out 1456 (publicKey seed)
  nonceBytes : FrameBytes root out 1616 (nonce seed message)

theorem pairedNonce {base rootA rootB scopeA scopeB} {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    {seedA seedB} (expA : ExpandedSeed base rootA s seedA) (expB : ExpandedSeed base rootB t seedB)
    (pointA : PointInputs base rootA scopeA) (pointB : PointInputs base rootB scopeB)
    (hashA : HashInputs base rootA scopeA) (hashB : HashInputs base rootB scopeB)
    (stack : rootA.reg 2#5 = rootB.reg 2#5) (message : rootA.reg 11#5 = rootB.reg 11#5)
    (offset : hashA.hash.message.offset = hashB.hash.message.offset)
    (count : hashA.hash.message.bytes.size = hashB.hash.message.bytes.size) :
    ∃ nextA nextB outA outB tail,
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      NonceReady base rootA outA seedA hashA.hash.message.bytes ∧
      NonceReady base rootB outB seedB hashB.hash.message.bytes ∧
      StageFacts s t outA outB tail.length (20000 * hashA.hash.message.bytes.size + 3000000) := by
  have read {root out seed} (e : ExpandedSeed base root out seed) :
      FrameBytes root out 1360 (expandedScalar seed) ∧ FrameBytes root out 1392 (expandedPrefix seed) := by
    constructor
    · unfold FrameBytes
      rw [show (1360 : Nat) = 1360 + 0 from rfl, workspace, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact e.scalar
    · intro i
      change out.mem.read8 (frameBase root + BitVec.ofNat 64 (1360 + 32) + BitVec.ofNat 64 i.val) = _
      rw [workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact e.noncePrefix i
  have ea := read expA
  have eb := read expB
  obtain ⟨_, _, _, _, front, pathA, pathB, cursorA, cursorB, keyA, keyB, writesA, writesB, first⟩ :=
    pairedPoint left right pointA.multiply pointB.multiply pointA.encode pointB.encode
      .publicKey stack expA.cursor expB.cursor ea.1 eb.1
  let argA := Digest.Arguments.ofFrame (slot := .nonce) (expandedPrefix seedA)
    (ea.2.pointKept .publicKey a.layout (by decide) writesA (by decide) (by decide) (by decide))
  let argB := Digest.Arguments.ofFrame (slot := .nonce) (expandedPrefix seedB)
    (eb.2.pointKept .publicKey b.layout (by decide) writesB (by decide) (by decide) (by decide))
  obtain ⟨nextA, nextB, outA, outB, back, ranA, ranB, endA, endB, _, _, nonceA, nonceB, hashWritesA, hashWritesB, second⟩ :=
    pairedHashReduce pathA pathB hashA.hash hashB.hash hashA.reduce hashB.reduce .nonce
      stack message offset count cursorA cursorB argA argB
  have preserve {root before mid out scope seed}
      (layout : RootLayout base root scope)
      (source : FrameBytes root before 1360 (expandedScalar seed))
      (key : FrameBytes root mid 1456 (publicKey seed))
      (pointMem : ∀ p, scope.protected p → ¬pointWrites .publicKey root p → mid.mem.read8 p = before.mem.read8 p)
      (hashMem : ∀ p, scope.protected p → ¬digestWrites .nonce root p → out.mem.read8 p = mid.mem.read8 p) :
      FrameBytes root out 1360 (expandedScalar seed) ∧ FrameBytes root out 1456 (publicKey seed) :=
    ⟨(source.pointKept .publicKey layout (by decide) pointMem (by decide) (by decide) (by decide)).digestKept
      .nonce layout (by decide) hashMem (by decide) (by decide) (by decide),
      key.digestKept .nonce layout (by decide) hashMem (by decide) (by decide) (by decide)⟩
  have pa := preserve a.layout ea.1 keyA writesA hashWritesA
  have pb := preserve b.layout eb.1 keyB writesB hashWritesB
  refine ⟨nextA, nextB, outA, outB, front ++ back, by simpa only [List.append_assoc] using ranA,
    by simpa only [List.append_assoc] using ranB, ⟨endA, (expA.saved.pointKept .publicKey a.layout writesA).digestKept .nonce a.layout hashWritesA,
      pa.1, pa.2, nonceA⟩,
    ⟨endB, (expB.saved.pointKept .publicKey b.layout writesB).digestKept .nonce b.layout hashWritesB,
      pb.1, pb.2, nonceB⟩, ?_⟩
  simpa only [List.length_append, Nat.add_left_comm 1600000, Nat.add_assoc] using first.append second

#print axioms pairedNonce

end Crypto.Ed25519.Sign.RISCV64
