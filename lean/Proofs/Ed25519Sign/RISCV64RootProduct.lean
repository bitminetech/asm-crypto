import Proofs.Ed25519Sign.RISCV64Product

namespace Crypto.Ed25519.Sign.RISCV64.ScalarMultiply

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Ed25519.ScalarMul.RISCV64 (reordered)
open Crypto.Ed25519.ScalarMul.RISCV64.Standard (Invocation Result expected encoded codeRegion stableRegisters)
open Crypto.Ed25519.ScalarMulImage.RISCV64 (instructions)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul.RISCV64 (initialRegisters saveRegs stackRegion resultRegion leftRegion rightRegion constantRegion)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Ed25519.ScalarMul (rfcMontgomery generic_at_order)
open Crypto.Ed25519.ScalarAdd (order orderBytes)
open Crypto.HMACSHA256 (regionSlice)
open Arithmetic (pool Pool)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem blockAt_limbs (s : CPU) (p : Addr) : blockAt s.mem p = toLE 32 (readLimbs s.mem p).value :=
  blockAt_words s.mem p

theorem blockValue (s : CPU) (p : Addr) : ofLE (blockAt s.mem p) = (readLimbs s.mem p).value := by
  rw [blockAt_words, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (readLimbs s.mem p).value_lt

structure Operands (slot : Slot) (root before : CPU) (left right : Vector UInt8 32) : Prop where
  leftBytes : FrameBytes root before slot.left left
  rightBytes : slot = .challenge → FrameBytes root before 1648 right
  r2 : slot = .unscale → right = montgomeryR2
  bounded : slot = .challenge → ofLE right < order

theorem Operands.entered {base root scope before s slot left right}
    (pre : Operands slot root before left right)
    (layout : RootLayout base root scope) (abi : ABI slot base root s)
    (data : Pool base s) (memory : ∀ p, scope.protected p → s.mem.read8 p = before.mem.read8 p) :
    blockAt s.mem (leftRegion (reordered s)).base = left ∧ blockAt s.mem (rightRegion (reordered s)).base = right ∧
      (slot = .challenge → (readLimbs s.mem (rightArea slot base root).base).value < order) := by
  have leftAt : FrameBytes root s slot.left left := pre.leftBytes.kept layout
    (by cases slot <;> decide) (written := fun _ => False) (fun p own _ => memory p own) (fun _ _ => not_false)
  have g := geometry abi
  have l : blockAt s.mem (leftRegion (reordered s)).base = left := by
    rw [g.left]
    exact leftAt.reader
  have r : blockAt s.mem (rightRegion (reordered s)).base = right := by
    rw [g.right]
    cases slot
    · have atFrame := (pre.rightBytes rfl).kept layout (by decide : 1648 + 32 ≤ 1952)
        (written := fun _ => False) (fun p own _ => memory p own) (fun _ _ => not_false)
      exact atFrame.reader
    · rw [pre.r2 rfl]
      change blockAt s.mem ((pool base).base + 72#64) = _
      rw [blockAt_limbs, data.r2]
      rfl
  exact ⟨l, r, fun h => by rw [← (geometry abi).right, ← blockValue, r]; exact pre.bounded h⟩

theorem value {base root out slot left right}
    {call : Invocation (productBase base)} (abi : ABI slot base root call.cpu)
    (data : Pool base call.cpu) (result : Result call out)
    (leftBytes : blockAt call.cpu.mem (leftRegion (reordered call.cpu)).base = left)
    (rightBytes : blockAt call.cpu.mem (rightRegion (reordered call.cpu)).base = right) :
    FrameBytes root out slot.output (rfcMontgomery left right) := by
  have g := geometry abi
  have modBase : (constantRegion (reordered call.cpu)).base = (pool base).base := by
    rw [g.constants]
    change (pool base).base + 0#64 = _
    exact BitVec.add_zero _
  have h := result.output
  unfold expected encoded at h
  rw [← blockAt_limbs, ← blockAt_limbs, ← blockAt_limbs, ← blockAt_limbs,
    modBase, blockAt_limbs call.cpu (pool base).base, data.order,
    show toLE 32 order = orderBytes from rfl, leftBytes, rightBytes, generic_at_order, g.output] at h
  exact BytesAt.ofReader h

theorem placement {base root scope} (input : Input base root scope)
    (call : Invocation (productBase base)) : ChunkCodePlacement instructions (productBase base) call.cpu.mem :=
  ⟨input.text.ram, call.executable, by unfold ChunkPacked; decide +kernel⟩

theorem ram {base root scope s slot} (input : Input base root scope)
    (layout : RootLayout base root scope) (abi : ABI slot base root s)
    (p : Addr) (hit : (scopeAt (productBase base) s).protected p) : RAMWindow p 1 := by
  have g := geometry abi
  rcases hit with (h | h | h | h) | h | h
  · exact Reduce.byteRAM (r := codeRegion (productBase base)) input.text.ram h
  · exact Reduce.byteRAM (r := regionSlice (rootFrame root) slot.left 32)
      (layout.expand.stack.offset (k := slot.left) (size := 32) (by cases slot <;> decide) (by decide)) (g.left ▸ h)
  · exact Reduce.byteRAM (r := rightArea slot base root)
      (by cases slot <;> exact rightRAM input layout) (g.right ▸ h)
  · exact Reduce.byteRAM (r := pool base) input.poolData.ram (g.modulus ▸ h)
  · exact Reduce.byteRAM (r := regionSlice (rootFrame root) slot.output 32)
      (layout.expand.stack.offset (k := slot.output) (size := 32) (by cases slot <;> decide) (by decide)) (g.output ▸ h)
  · exact Reduce.byteRAM (r := regionSlice (rootFrame root) 1328 32)
      (layout.expand.stack.offset (k := 1328) (size := 32) (by decide) (by decide)) (g.scratch ▸ h)

def written (slot : Slot) (root : CPU) (p : Addr) : Prop :=
  (regionSlice (rootFrame root) slot.output 32).Contains p ∨ (regionSlice (rootFrame root) 1328 32).Contains p

theorem rootPair {base rootA rootB scopeA scopeB} {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (pathA : Progress a envA tick events m s) (pathB : Progress b envB tick events n t)
    (inA : Input base rootA scopeA) (inB : Input base rootB scopeB)
    (slot : Slot) (stack : rootA.reg 2#5 = rootB.reg 2#5)
    (cursorA : Cursor base rootA s (stageStart slot.stage)) (cursorB : Cursor base rootB t (stageStart slot.stage))
    {leftA rightA leftB rightB}
    (argsA : Operands slot rootA s leftA rightA) (argsB : Operands slot rootB t leftB rightB) :
    ∃ nextA nextB outA outB tail,
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA (stageSite slot.stage + 4) ∧ Cursor base rootB outB (stageSite slot.stage + 4) ∧
      FrameBytes rootA outA slot.output (rfcMontgomery leftA rightA) ∧
      FrameBytes rootB outB slot.output (rfcMontgomery leftB rightB) ∧
      (∀ p, scopeA.protected p → ¬written slot rootA p → outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬written slot rootB p → outB.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t outA outB tail.length (16 + 2000) := by
  obtain ⟨midA, midB, u, v, front, preA, preB, enteredA, enteredB, memA, memB, dispatched⟩ :=
    pairedDispatch pathA pathB slot.stage cursorA.pc cursorB.pc
  have abiA := childABI cursorA enteredA
  have abiB := childABI cursorB enteredB
  let dataA := inA.poolData.advance preA inA.poolShared
  let dataB := inB.poolData.advance preB inB.poolShared
  have valuesA := argsA.entered a.layout abiA dataA memA
  have valuesB := argsB.entered b.layout abiB dataB memB
  let callA := inA.admit preA abiA valuesA.2.2
  let callB := inB.admit preB abiB valuesB.2.2
  have locA := enteredA.locals (by cases slot <;> decide) cursorA
  have locB := enteredB.locals (by cases slot <;> decide) cursorB
  have same : PublicFlow initialRegisters callA.cpu callB.cpu := by
    refine ⟨abiA.pc.trans abiB.pc.symm, ?_⟩
    intro reg member
    change u.reg reg = v.reg reg
    simp only [initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact abiA.returns.trans abiB.returns.symm
    · change u.reg 2#5 = v.reg 2#5
      rw [abiA.stack, abiB.stack, stack]
    · change u.reg 10#5 = v.reg 10#5
      rw [abiA.left, abiB.left]
      unfold frameBase
      rw [stack]
    · change u.reg 11#5 = v.reg 11#5
      rw [abiA.right, abiB.right]
      cases slot <;> simp only [rightArea, regionSlice, rootFrame, frameBase, stack]
    · exact abiA.modulus.trans abiB.modulus.symm
    · change u.reg 13#5 = v.reg 13#5
      rw [abiA.output, abiB.output]
      unfold frameBase
      rw [stack]
  have ownA := contained inA a.layout abiA
  have ownB := contained inB b.layout abiB
  obtain ⟨tail, nextA, nextB, outA, outB, runA, runB, stateA, stateB, sysA, sysB, valA, valB, rightsA, rightsB, count⟩ :=
    paired callA callB same ownA ownB (placement inA callA) (placement inB callB)
      (ram inA a.layout abiA) (ram inB b.layout abiB) envA envB (tick + (events ++ front).length)
      (tick + (events ++ front).length) midA midB preA.board preB.board preA.state preB.state
  have returnCursor {base root slot} {c : Invocation (productBase base)} {out}
      (abi : ABI slot base root c.cpu) (locals : StageLocals base root c.cpu) (value : Result c out) :
      Cursor base root out (stageSite slot.stage + 4) :=
    ⟨value.pc.trans abi.returns, value.stack.trans locals.stack,
      (value.saved 8 (by decide)).trans locals.message,
      (value.saved 9 (by decide)).trans locals.signature, (value.saved 18 (by decide)).trans locals.modulus⟩
  have outsideChild {root s} (abi : ABI slot base root s) {p} (h : ¬written slot root p) :
      ¬(scopeAt (productBase base) s).exclusive p := by
    have g := geometry abi
    rintro (outHit | stackHit)
    · exact h (.inl (g.output ▸ outHit))
    · exact h (.inr (g.scratch ▸ stackHit))
  refine ⟨nextA, nextB, outA, outB, front ++ tail,
    by simpa only [List.append_assoc] using (preA.append runA stateA sysA
      (fun e h access seen => ownA.access (rightsA e h access seen))),
    by simpa only [List.append_assoc] using (preB.append runB stateB sysB
      (fun e h access seen => ownB.access (rightsB e h access seen))),
    returnCursor abiA locA valA, returnCursor abiB locB valB,
    value abiA dataA valA valuesA.1 valuesA.2.1, value abiB dataB valB valuesB.1 valuesB.2.1, ?_, ?_, ?_⟩
  · exact fun p own away => (workByte_kept runA rightsA own (outsideChild abiA away)).trans (memA p own)
  · exact fun p own away => (workByte_kept runB rightsB own (outsideChild abiB away)).trans (memB p own)
  · have keep {c : Invocation (productBase base)} {o} (result : Result c o) : PlatformPreserved c.cpu o := by
      rintro r (rfl | rfl)
      · exact result.saved 3 (by decide +kernel)
      · exact result.saved 4 (by decide +kernel)
    have limit : tail.length ≤ 2000 := count.trans (by decide +kernel)
    simpa only [List.length_append] using dispatched.append (⟨limit, keep valA, keep valB⟩ : StageFacts u v outA outB tail.length _)

#print axioms rootPair
end Crypto.Ed25519.Sign.RISCV64.ScalarMultiply
