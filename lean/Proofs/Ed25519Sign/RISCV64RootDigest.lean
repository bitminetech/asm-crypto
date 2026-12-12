import Proofs.Ed25519Sign.RISCV64DigestResources

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline
open Crypto.Ed25519.Hash.RISCV64 (NativeCall PublicCall ScheduledResult)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (ByteList)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Digest.Input (base : Addr) (root : CPU) (scope : BorrowScope) where
  n : Nat
  message : ByteList
  descriptor : Digest.Message root root message n
  layout : Digest.Layout base root scope n
  text : Digest.Text base root
  literals : Digest.Literals base root
  bound : 64 + message.bytes.size < 2 ^ 64

def Digest.Input.admit {base root scope} {entry : Entry base root scope} {env tick events m s slot}
    (input : Digest.Input base root scope) (pre : Progress entry env tick events m s)
    (abi : Digest.ABI slot base root s) (bytes : ByteArray) (size : bytes.size = 8 * slot.words)
    (value : ∀ j : Fin bytes.size, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = bytes[j.val]!.toBitVec) :
    NativeCall (Digest.hashBase base) :=
  Digest.admit input.layout abi (entry.layout.advance pre.ran pre.owned).stack
    (input.text.advance input.layout pre.ran pre.owned) (input.literals.advance input.layout pre.ran pre.owned)
    input.message (input.descriptor.advance input.layout pre.ran pre.owned) bytes size value input.bound

structure Digest.Arguments (slot : Digest.Slot) (root s : CPU) where
  bytes : ByteArray
  size : bytes.size = 8 * slot.words
  value : ∀ j : Fin bytes.size, s.mem.read8 (root.reg 2#5 - 592#64 +
      BitVec.ofNat 64 slot.prefixOffset + BitVec.ofNat 64 j.val) = bytes[j.val]!.toBitVec

theorem Digest.Arguments.pass {base root before s slot scope} (args : Digest.Arguments slot root before)
    (layout : RootLayout base root scope) (abi : Digest.ABI slot base root s)
    (keep : ∀ p, scope.protected p → s.mem.read8 p = before.mem.read8 p) :
    ∀ j : Fin args.bytes.size, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = args.bytes[j.val]!.toBitVec := by
  intro j
  obtain ⟨_, pref, _, _, _⟩ := Digest.geometry abi 0
  let r := Crypto.Ed25519.Hash.RISCV64.prefixRegion s slot.words
  have fit : 1360 + slot.prefixOffset + slot.prefixOffset ≤ 1952 := by cases slot <;> decide
  have valid : r.Valid := by
    change (Crypto.Ed25519.Hash.RISCV64.prefixRegion s slot.words).Valid
    rw [pref]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ layout.wrapper.stack.ram.noWrap fit
  have hit := caller_region_contains_offset r valid j.val (show j.val < 8 * slot.words from args.size ▸ j.isLt)
  have inside : (Crypto.HMACSHA256.regionSlice (rootFrame root) (1360 + slot.prefixOffset) slot.prefixOffset).Contains
      (r.base + BitVec.ofNat 64 j.val) := by
    rw [← pref]
    exact hit
  have memory := keep _ (.inr (layout.expand.inside fit inside))
  exact memory.trans (by simpa only [show r.base = s.reg 10#5 from rfl, abi.prefixPtr, abi.stack] using args.value j)

theorem pairedDigest {base rootA rootB scopeA scopeB}
    {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (inputA : Digest.Input base rootA scopeA) (inputB : Digest.Input base rootB scopeB)
    (slot : Digest.Slot) (stack : rootA.reg 2#5 = rootB.reg 2#5)
    (message : rootA.reg 11#5 = rootB.reg 11#5)
    (offset : inputA.message.offset = inputB.message.offset)
    (count : inputA.message.bytes.size = inputB.message.bytes.size)
    (cursorA : Cursor base rootA s (stageStart slot.stage))
    (cursorB : Cursor base rootB t (stageStart slot.stage))
    (argA : Digest.Arguments slot rootA s) (argB : Digest.Arguments slot rootB t) :
    ∃ (nextA nextB : Machine) (outA outB : CPU) (tail : List (List Access))
      (callA callB : NativeCall (Digest.hashBase base)) (midA midB : Machine),
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA (stageSite slot.stage + 4) ∧ Cursor base rootB outB (stageSite slot.stage + 4) ∧
      Digest.ABI slot base rootA callA.cpu ∧ Digest.ABI slot base rootB callB.cpu ∧
      callA.prefixBytes = argA.bytes ∧ callB.prefixBytes = argB.bytes ∧
      callA.message = inputA.message ∧ callB.message = inputB.message ∧
      ScheduledResult callA midA nextA outA ∧ ScheduledResult callB midB nextB outB ∧
      (∀ p, scopeA.protected p → ¬callA.scope.exclusive p → outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬callB.scope.exclusive p → outB.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t outA outB tail.length (16 + (20000 * inputA.message.bytes.size + 1365600)) := by
  obtain ⟨midA, midB, u, v, front, preA, preB, enteredA, enteredB, memA, memB, dispatched⟩ :=
    pairedDispatch left right slot.stage cursorA.pc cursorB.pc
  have abiA := Digest.childABI cursorA enteredA
  have abiB := Digest.childABI cursorB enteredB
  let callA := inputA.admit preA abiA argA.bytes argA.size (argA.pass a.layout abiA memA)
  let callB := inputB.admit preB abiB argB.bytes argB.size (argB.pass b.layout abiB memB)
  have localA := enteredA.locals (by cases slot <;> decide) cursorA
  have localB := enteredB.locals (by cases slot <;> decide) cursorB
  have same : PublicCall callA.closeCall.toStreamingCall callB.closeCall.toStreamingCall := by
    have sp : u.reg 2#5 = v.reg 2#5 := by rw [abiA.stack, abiB.stack, stack]
    exact ⟨sp, by change u.reg 10#5 = v.reg 10#5; rw [abiA.prefixPtr, abiB.prefixPtr, sp],
      abiA.count.trans abiB.count.symm, abiA.message.trans (message.trans abiB.message.symm),
      by change u.reg 13#5 = v.reg 13#5; rw [abiA.output, abiB.output, sp],
      abiA.link.trans abiB.link.symm, rfl, offset, count⟩
  have insideA := Digest.contained inputA.layout abiA (a.layout.advance preA.ran preA.owned).stack
  have insideB := Digest.contained inputB.layout abiB (b.layout.advance preB.ran preB.owned).stack
  obtain ⟨tail, nextA, nextB, outA, outB, runA, runB, valA, valB, ownA, ownB, bound⟩ :=
    Digest.paired callA callB same insideA insideB envA envB (tick + (events ++ front).length)
      (tick + (events ++ front).length) midA midB preA.board preB.board preA.state preB.state
  refine ⟨nextA, nextB, outA, outB, front ++ tail, callA, callB, midA, midB,
    by simpa only [List.append_assoc] using (preA.append runA valA.state valA.machine
      (fun e h access seen => insideA.access (ownA e h access seen))),
    by simpa only [List.append_assoc] using (preB.append runB valB.state valB.machine
      (fun e h access seen => insideB.access (ownB e h access seen))),
    localA.returned (valA.abi.pc.trans abiA.link) valA.abi.stack valA.abi.saved,
    localB.returned (valB.abi.pc.trans abiB.link) valB.abi.stack valB.abi.saved,
    abiA, abiB, rfl, rfl, rfl, rfl, valA, valB, ?_, ?_, ?_⟩
  · exact fun p own away => (workByte_kept runA ownA own away).trans (memA p own)
  · exact fun p own away => (workByte_kept runB ownB own away).trans (memB p own)
  · simpa only [List.length_append] using dispatched.append (⟨bound, valA.platform, valB.platform⟩ : StageFacts u v outA outB tail.length _)

#print axioms pairedDigest

end Crypto.Ed25519.Sign.RISCV64
