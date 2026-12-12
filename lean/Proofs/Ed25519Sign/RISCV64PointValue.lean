import Proofs.Ed25519Sign.RISCV64RootPoint
import Proofs.Ed25519Sign.RISCV64Values
import Proofs.Ed25519ScalarReduce.ARMScheduled

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_words)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Reference.Ed25519SignRFC (encodeMultiple)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open EthLib.Base.ByteOrder (toLE_ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem Multiply.value {base root scope before out slot scalar} (layout : RootLayout base root scope)
    {call : PointMul.RISCV64.Call (Multiply.mulBase base)} (abi : Multiply.ABI slot base root call.cpu)
    (result : PointMul.RISCV64.ReferenceResult call out)
    (readPoint : PointAdd.RISCV64.pointAt call.cpu (PointMul.RISCV64.inputRegion call.cpu).base = basePointBytes)
    (input : FrameBytes root before (1360 + slot.scalarOffset) scalar)
    (kept : ∀ p, scope.protected p → call.cpu.mem.read8 p = before.mem.read8 p) :
    PointMul.Result scalar basePointBytes
      (PointAdd.RISCV64.pointAt out (root.reg 2#5 - 592#64 + 352#64)) basePointBytes_formed := by
  have geom := Multiply.geometry abi
  have readScalar : PointMul.RISCV64.scalarAt call.cpu (PointMul.RISCV64.scalarRegion call.cpu).base = scalar := by
    apply BytesAt.reader
    rw [geom.2.1]
    exact input.kept layout (by cases slot <;> decide)
      (written := fun _ => False) (fun p held _ => kept p held) (fun _ _ => not_false)
  have dest : (PointMul.RISCV64.outputRegion call.cpu).base = root.reg 2#5 - 592#64 + 352#64 := abi.result
  have used := result.value
  rw [readScalar, dest] at used
  simpa only [readPoint] using used

theorem fieldAt_bytes (s : CPU) (addr : Addr) : fieldAt s addr = blockAt s.mem addr := by
  unfold fieldAt
  rw [blockAt_words, ← toLE_ofLE (Crypto.X25519.Add.RISCV64.memoryWords s addr).bytes,
    Crypto.X25519.Add.ofLE_words]
  rfl

theorem Encode.value {base root s out slot scalar} {call : PointEncode.RISCV64.Call (Encode.encodeBase base)}
    (abi : Encode.ABI slot base root call.cpu) (result : PointEncode.RISCV64.ReferenceResult call out)
    (same : PointEncode.RISCV64.pointAt call.cpu = PointAdd.RISCV64.pointAt s (root.reg 2#5 - 592#64 + 352#64))
    (prepared : PointMul.Result scalar basePointBytes
      (PointAdd.RISCV64.pointAt s (root.reg 2#5 - 592#64 + 352#64)) basePointBytes_formed) :
    FrameBytes root out (1360 + slot.output) (encodeMultiple scalar) := by
  have dest : (PointEncode.RISCV64.outputRegion call.cpu).base = root.reg 2#5 - 592#64 + BitVec.ofNat 64 slot.output :=
    abi.output
  have compressed := result.bytes
  rw [fieldAt_bytes, dest, same, point_encoding scalar _ prepared] at compressed
  unfold FrameBytes
  rw [workspace]
  exact BytesAt.ofReader compressed

def encodeSlot : Multiply.Slot → Encode.Slot
  | .publicKey => .publicKey
  | .nonce => .nonce

def pointWrites (slot : Multiply.Slot) (root : CPU) (p : Addr) : Prop :=
  (regionSlice (rootFrame root) 112 1248).Contains p ∨
    (regionSlice (rootFrame root) 1712 128).Contains p ∨
    (regionSlice (rootFrame root) (1360 + (encodeSlot slot).output) 32).Contains p

theorem pairedPoint {base rootA rootB scopeA scopeB}
    {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (mulA : Multiply.Input base rootA scopeA) (mulB : Multiply.Input base rootB scopeB)
    (encA : Encode.Input base rootA scopeA) (encB : Encode.Input base rootB scopeB)
    (slot : Multiply.Slot) (stack : rootA.reg 2#5 = rootB.reg 2#5)
    (cursorA : Cursor base rootA s (stageStart slot.stage))
    (cursorB : Cursor base rootB t (stageStart slot.stage)) {scalarA scalarB}
    (scalarAtA : FrameBytes rootA s (1360 + slot.scalarOffset) scalarA)
    (scalarAtB : FrameBytes rootB t (1360 + slot.scalarOffset) scalarB) :
    ∃ nextA nextB outA outB tail,
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA (stageSite (encodeSlot slot).stage + 4) ∧
      Cursor base rootB outB (stageSite (encodeSlot slot).stage + 4) ∧
      FrameBytes rootA outA (1360 + (encodeSlot slot).output) (encodeMultiple scalarA) ∧
      FrameBytes rootB outB (1360 + (encodeSlot slot).output) (encodeMultiple scalarB) ∧
      (∀ p, scopeA.protected p → ¬pointWrites slot rootA p → outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬pointWrites slot rootB p → outB.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t outA outB tail.length 1600000 := by
  obtain ⟨_, _, u, v, front, _, _, preA, preB, atA, atB, abiA, abiB,
      valA, valB, baseA, baseB, memA, memB, keptA, keptB, first⟩ :=
    pairedMultiply left right mulA mulB slot stack cursorA cursorB
  have productA := Multiply.value a.layout abiA valA baseA scalarAtA memA
  have productB := Multiply.value b.layout abiB valB baseB scalarAtB memB
  have savedA : Cursor base rootA u (stageStart (encodeSlot slot).stage) := by cases slot <;> exact atA
  have savedB : Cursor base rootB v (stageStart (encodeSlot slot).stage) := by cases slot <;> exact atB
  have formedA := Exists.elim productA (fun h _ => h)
  have formedB := Exists.elim productB (fun h _ => h)
  obtain ⟨nextA, nextB, outA, outB, back, _, _, postA, postB, endA, endB, encABI_A, encABI_B,
      resultA, resultB, sourceA, sourceB, finalA, finalB, second⟩ :=
    pairedEncode preA preB encA encB formedA formedB (encodeSlot slot) stack savedA savedB
  have valueA := Encode.value encABI_A resultA sourceA productA
  have valueB := Encode.value encABI_B resultB sourceB productB
  have kept {base root scope} {before mid out : CPU} {mul : PointMul.RISCV64.Call (Multiply.mulBase base)}
      {enc : PointEncode.RISCV64.Call (Encode.encodeBase base)}
      (layout : RootLayout base root scope) (abi : Multiply.ABI slot base root mul.cpu)
      (encABI : Encode.ABI (encodeSlot slot) base root enc.cpu)
      (left : ∀ p, scope.protected p → ¬(PointMul.RISCV64.borrow (Multiply.mulBase base) mul.cpu).exclusive p →
        mid.mem.read8 p = before.mem.read8 p)
      (right : ∀ p, scope.protected p → ¬(PointEncode.RISCV64.borrow (Encode.encodeBase base) enc.cpu).exclusive p →
        out.mem.read8 p = mid.mem.read8 p) :
      ∀ p, scope.protected p → ¬pointWrites slot root p → out.mem.read8 p = before.mem.read8 p := by
    intro p own away
    have g := Multiply.geometry abi
    have h := Encode.geometry encABI
    have scratch : (regionSlice (rootFrame root) 880 480).Contains p →
        (regionSlice (rootFrame root) 112 1248).Contains p := by
      intro hit
      have slice : (regionSlice (rootFrame root) 880 480) =
          regionSlice (regionSlice (rootFrame root) 112 1248) 768 480 := by
        unfold regionSlice
        rw [BitVec.add_assoc]
        rfl
      rw [slice] at hit
      exact Crypto.HMACSHA256.regionSlice_inside _ _ _
        (regionSlice_valid (rootFrame root) 112 1248 layout.expand.stack.noWrap (by decide : 112 + 1248 ≤ 1952))
        (by change 768 + 480 ≤ 1248; decide) p hit
    refine (right p own ?_).trans (left p own ?_)
    · rintro (stackHit | outputHit)
      · exact away (.inl (scratch (h.1 ▸ stackHit)))
      · exact away (.inr (.inr (h.2.2 ▸ outputHit)))
    · rintro (stackHit | outputHit)
      · exact away (.inl (g.1 ▸ stackHit))
      · exact away (.inr (.inl (g.2.2.2 ▸ outputHit)))
  exact ⟨nextA, nextB, outA, outB, front ++ back,
    by simpa only [List.append_assoc] using postA, by simpa only [List.append_assoc] using postB,
    endA, endB, valueA, valueB, kept a.layout abiA encABI_A keptA finalA,
    kept b.layout abiB encABI_B keptB finalB,
    by simpa only [List.length_append] using (first.append second).weaken (by decide +kernel)⟩

#print axioms pairedPoint

end Crypto.Ed25519.Sign.RISCV64
