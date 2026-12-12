import Proofs.Ed25519Sign.RISCV64Sum
import Proofs.Ed25519Sign.RISCV64RootProduct

namespace Crypto.Ed25519.Sign.RISCV64.ScalarAddition

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Ed25519.ScalarAdd.RISCV64 (SameAddresses)
open Crypto.Ed25519.ScalarAdd.RISCV64.Standard
open private expected encodeLimbs clobbers from Proofs.Ed25519ScalarAdd.RISCV64Ambient
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Ed25519.ScalarAdd (rfcAdd generic_at_order order orderBytes)
open Crypto.HMACSHA256 (regionSlice)
open Arithmetic (pool Pool)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Operands (root before : CPU) (left right : Vector UInt8 32) : Prop where
  leftBytes : FrameBytes root before 1616 left
  rightBytes : FrameBytes root before 1488 right
  leftBound : ofLE left < order
  rightBound : ofLE right < order

theorem Operands.entered {base root scope before s left right}
    (operands : Operands root before left right) (layout : RootLayout base root scope) (abi : ABI base root s)
    (memory : ∀ p, scope.protected p → s.mem.read8 p = before.mem.read8 p) :
    blockAt s.mem (frameBase root + 1616#64) = left ∧ blockAt s.mem (frameBase root + 1488#64) = right ∧
    (readLimbs s.mem (frameBase root + 1616#64)).value < order ∧
    (readLimbs s.mem (frameBase root + 1488#64)).value < order := by
  have l : FrameBytes root s 1616 left := operands.leftBytes.kept layout (by decide)
    (written := fun _ => False) (fun p own _ => memory p own) (fun _ _ => not_false)
  have r : FrameBytes root s 1488 right := operands.rightBytes.kept layout (by decide)
    (written := fun _ => False) (fun p own _ => memory p own) (fun _ _ => not_false)
  have readL : blockAt s.mem (frameBase root + 1616#64) = left := l.reader
  have readR : blockAt s.mem (frameBase root + 1488#64) = right := r.reader
  exact ⟨readL, readR, by rw [← ScalarMultiply.blockValue, readL]; exact operands.leftBound,
    by rw [← ScalarMultiply.blockValue, readR]; exact operands.rightBound⟩

theorem value {base root out left right}
    {call : Invocation 136 (sumBase base)} (abi : ABI base root call.cpu)
    (data : Pool base call.cpu) (result : Result call out)
    (leftBytes : blockAt call.cpu.mem (frameBase root + 1616#64) = left)
    (rightBytes : blockAt call.cpu.mem (frameBase root + 1488#64) = right) :
    BytesAt out (root.reg 12#5 + 32#64) (rfcAdd left right) := by
  have h := result.bytes
  unfold expected encodeLimbs at h
  change toLE 32 (readLimbs out.mem (call.cpu.reg 13#5)).value =
    Crypto.P256.ModAdd.referenceBytes (toLE 32 (readLimbs call.cpu.mem (call.cpu.reg 10#5)).value)
      (toLE 32 (readLimbs call.cpu.mem (call.cpu.reg 11#5)).value)
      (toLE 32 (readLimbs call.cpu.mem (call.cpu.reg 12#5)).value) at h
  rw [← ScalarMultiply.blockAt_limbs, ← ScalarMultiply.blockAt_limbs, ← ScalarMultiply.blockAt_limbs, abi.left, abi.right, abi.modulus,
    data.order, show toLE 32 order = orderBytes from rfl, leftBytes, rightBytes, generic_at_order, abi.output] at h
  exact BytesAt.ofReader h

theorem ram {base root scope s} (input : Input base root scope)
    (layout : RootLayout base root scope) (abi : ABI base root s)
    (p : Addr) (hit : (scopeAt 136 (sumBase base) s).protected p) : RAMWindow p 1 := by
  have g := geometry abi
  rcases hit with (h | h | h | h) | h
  · exact Reduce.byteRAM (r := codeRegion (sumBase base)) input.text.ram h
  · exact Reduce.byteRAM (r := regionSlice (rootFrame root) 1616 32)
      (layout.expand.stack.offset (k := 1616) (size := 32) (by decide) (by decide)) (g.left ▸ h)
  · exact Reduce.byteRAM (r := regionSlice (rootFrame root) 1488 32)
      (layout.expand.stack.offset (k := 1488) (size := 32) (by decide) (by decide)) (g.right ▸ h)
  · exact Reduce.byteRAM (r := pool base) input.poolData.ram (g.modulus ▸ h)
  · exact Reduce.byteRAM (r := signatureRegion root) layout.wrapper.signature.ram
      (g.signatureContains layout.wrapper.signature.ram h)

theorem rootPair {base rootA rootB scopeA scopeB} {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (pathA : Progress a envA tick events m s) (pathB : Progress b envB tick events n t)
    (inA : Input base rootA scopeA) (inB : Input base rootB scopeB)
    (stack : rootA.reg 2#5 = rootB.reg 2#5) (signature : rootA.reg 12#5 = rootB.reg 12#5)
    (cursorA : Cursor base rootA s (stageStart .scalarAdd)) (cursorB : Cursor base rootB t (stageStart .scalarAdd))
    {leftA rightA leftB rightB}
    (argsA : Operands rootA s leftA rightA) (argsB : Operands rootB t leftB rightB) :
    ∃ nextA nextB outA outB tail,
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA 200 ∧ Cursor base rootB outB 200 ∧
      BytesAt outA (rootA.reg 12#5 + 32#64) (rfcAdd leftA rightA) ∧
      BytesAt outB (rootB.reg 12#5 + 32#64) (rfcAdd leftB rightB) ∧
      (∀ p, scopeA.protected p → ¬(suffixRegion rootA).Contains p → outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬(suffixRegion rootB).Contains p → outB.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t outA outB tail.length (16 + 2000) := by
  obtain ⟨midA, midB, u, v, front, preA, preB, enteredA, enteredB, memA, memB, dispatched⟩ :=
    pairedDispatch pathA pathB .scalarAdd cursorA.pc cursorB.pc
  have abiA := childABI cursorA enteredA
  have abiB := childABI cursorB enteredB
  let dataA := inA.poolData.advance preA inA.poolShared
  let dataB := inB.poolData.advance preB inB.poolShared
  have valuesA := argsA.entered a.layout abiA memA
  have valuesB := argsB.entered b.layout abiB memB
  let callA := inA.admit preA abiA valuesA.2.2.1 valuesA.2.2.2
  let callB := inB.admit preB abiB valuesB.2.2.1 valuesB.2.2.2
  have locA := enteredA.locals (by decide) cursorA
  have locB := enteredB.locals (by decide) cursorB
  have same : SameAddresses callA.cpu callB.cpu := by
    refine ⟨abiA.pc.trans abiB.pc.symm, ?_, ?_, abiA.modulus.trans abiB.modulus.symm, ?_,
      abiA.returns.trans abiB.returns.symm, ?_⟩
    · change u.reg 10#5 = v.reg 10#5
      rw [abiA.left, abiB.left]
      unfold frameBase
      rw [stack]
    · change u.reg 11#5 = v.reg 11#5
      rw [abiA.right, abiB.right]
      unfold frameBase
      rw [stack]
    · change u.reg 13#5 = v.reg 13#5
      rw [abiA.output, abiB.output, signature]
    · change u.reg 2#5 = v.reg 2#5
      rw [abiA.stack, abiB.stack, stack]
  have ownA := contained inA a.layout abiA
  have ownB := contained inB b.layout abiB
  obtain ⟨tail, nextA, nextB, outA, outB, runA, runB, stateA, stateB, sysA, sysB, valA, valB, rightsA, rightsB, count⟩ :=
    paired callA callB same ownA ownB inA.text.ram inB.text.ram
      (ram inA a.layout abiA) (ram inB b.layout abiB) envA envB (tick + (events ++ front).length)
      (tick + (events ++ front).length) midA midB preA.board preB.board preA.state preB.state
  have returnCursor {base root} {c : Invocation 136 (sumBase base)} {out}
      (abi : ABI base root c.cpu) (locals : StageLocals base root c.cpu) (value : Result c out) :
      Cursor base root out 200 :=
    ⟨value.returns.trans abi.returns, (value.saved 2 (by decide)).trans locals.stack,
      (value.saved 8 (by decide)).trans locals.message,
      (value.saved 9 (by decide)).trans locals.signature, (value.saved 18 (by decide)).trans locals.modulus⟩
  have outsideChild {root s} (abi : ABI base root s) {p} (h : ¬(suffixRegion root).Contains p) :
      ¬(scopeAt 136 (sumBase base) s).exclusive p := by
    change ¬(resultRegion s).Contains p
    rwa [(geometry abi).output]
  refine ⟨nextA, nextB, outA, outB, front ++ tail,
    by simpa only [List.append_assoc] using (preA.append runA stateA sysA
      (fun e h access seen => ownA.access (rightsA e h access seen))),
    by simpa only [List.append_assoc] using (preB.append runB stateB sysB
      (fun e h access seen => ownB.access (rightsB e h access seen))),
    returnCursor abiA locA valA, returnCursor abiB locB valB,
    value abiA dataA valA valuesA.1 valuesA.2.1, value abiB dataB valB valuesB.1 valuesB.2.1, ?_, ?_, ?_⟩
  · exact fun p own away => (workByte_kept runA rightsA own (outsideChild abiA away)).trans (memA p own)
  · exact fun p own away => (workByte_kept runB rightsB own (outsideChild abiB away)).trans (memB p own)
  · have keep {c : Invocation 136 (sumBase base)} {o} (result : Result c o) : PlatformPreserved c.cpu o := by
      rintro r (rfl | rfl)
      · exact result.saved 3 (by decide +kernel)
      · exact result.saved 4 (by decide +kernel)
    have limit : tail.length ≤ 2000 := count.le.trans (by decide +kernel)
    simpa only [List.length_append] using dispatched.append (⟨limit, keep valA, keep valB⟩ : StageFacts u v outA outB tail.length _)

#print axioms rootPair
end Crypto.Ed25519.Sign.RISCV64.ScalarAddition
