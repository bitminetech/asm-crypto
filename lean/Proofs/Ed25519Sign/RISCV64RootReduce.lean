import Proofs.Ed25519Sign.RISCV64Reduce

namespace Crypto.Ed25519.Sign.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Ed25519.ScalarReduce.RISCV64 (Invocation SamePublic Result inputAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem pairedReduce {base rootA rootB scopeA scopeB}
    {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (inputA : Reduce.Input base rootA scopeA) (inputB : Reduce.Input base rootB scopeB)
    (slot : Reduce.Slot) (stack : rootA.reg 2#5 = rootB.reg 2#5)
    (cursorA : Cursor base rootA s (stageStart slot.stage))
    (cursorB : Cursor base rootB t (stageStart slot.stage)) :
    ∃ (nextA nextB : Machine) (outA outB : CPU) (tail : List (List Access))
      (callA callB : Invocation (Reduce.reduceBase base)),
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA (stageSite slot.stage + 4) ∧ Cursor base rootB outB (stageSite slot.stage + 4) ∧
      Reduce.ABI slot base rootA callA.cpu ∧ Reduce.ABI slot base rootB callB.cpu ∧
      Result callA outA ∧ Result callB outB ∧
      (∀ p, scopeA.protected p → callA.cpu.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → callB.cpu.mem.read8 p = t.mem.read8 p) ∧
      (∀ p, scopeA.protected p → ¬(Crypto.Ed25519.ScalarReduce.RISCV64.scopeAt (Reduce.reduceBase base) callA.cpu).exclusive p →
        outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬(Crypto.Ed25519.ScalarReduce.RISCV64.scopeAt (Reduce.reduceBase base) callB.cpu).exclusive p →
        outB.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t outA outB tail.length (16 + Crypto.Ed25519.ScalarReduce.RISCV64.instructionCount) := by
  obtain ⟨midA, midB, u, v, front, preA, preB, enteredA, enteredB, memA, memB, dispatched⟩ :=
    pairedDispatch left right slot.stage cursorA.pc cursorB.pc
  have abiA := Reduce.childABI cursorA enteredA
  have abiB := Reduce.childABI cursorB enteredB
  let callA := inputA.admit preA abiA
  let callB := inputB.admit preB abiB
  have localA := enteredA.locals (by cases slot <;> decide) cursorA
  have localB := enteredB.locals (by cases slot <;> decide) cursorB
  have common : SamePublic callA.cpu callB.cpu := by
    exact ⟨by change u.reg 2#5 = v.reg 2#5; rw [abiA.stack, abiB.stack, stack],
      by change u.reg 10#5 = v.reg 10#5; rw [abiA.input, abiB.input, stack],
      by change u.reg 11#5 = v.reg 11#5; rw [abiA.output, abiB.output, stack],
      abiA.returns.trans abiB.returns.symm⟩
  have insideA := inputA.contained a.layout abiA
  have insideB := inputB.contained b.layout abiB
  obtain ⟨tail, nextA, nextB, outA, outB, runA, runB, stateA, stateB, sysA, sysB, valA, valB, ownA, ownB, count⟩ :=
    Reduce.paired callA callB common insideA insideB (inputA.placement a.layout abiA callA.holds_text)
      (inputB.placement b.layout abiB callB.holds_text) envA envB (tick + (events ++ front).length)
      (tick + (events ++ front).length) midA midB preA.board preB.board preA.state preB.state
  refine ⟨nextA, nextB, outA, outB, front ++ tail, callA, callB,
    by simpa only [List.append_assoc] using (preA.append runA stateA sysA
      (fun e h access seen => insideA.access (ownA e h access seen))),
    by simpa only [List.append_assoc] using (preB.append runB stateB sysB
      (fun e h access seen => insideB.access (ownB e h access seen))),
    localA.returned (valA.pc.trans abiA.returns) valA.stack valA.callee,
    localB.returned (valB.pc.trans abiB.returns) valB.stack valB.callee,
    abiA, abiB, valA, valB, memA, memB, ?_, ?_, ?_⟩
  · exact fun p own away => (workByte_kept runA ownA own away).trans (memA p own)
  · exact fun p own away => (workByte_kept runB ownB own away).trans (memB p own)
  · have platform {c : Invocation (Reduce.reduceBase base)} {o} (result : Result c o) : PlatformPreserved c.cpu o := by
      rintro r (rfl | rfl)
      · exact result.globalPointer
      · exact result.threadPointer
    simpa only [List.length_append] using dispatched.append (⟨count.le, platform valA, platform valB⟩ : StageFacts u v outA outB tail.length _)

#print axioms pairedReduce
end Crypto.Ed25519.Sign.RISCV64
