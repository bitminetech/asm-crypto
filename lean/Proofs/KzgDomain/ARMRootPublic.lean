import Proofs.KzgRootsOfUnity.ARMSerial
import Proofs.KzgRootsOfUnity.ARMSetupTrace
import Proofs.KzgRootsOfUnity.ARMRootTrace
import Proofs.KzgRootsOfUnity.ARMLoopTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents decodedEvents_length)
open Crypto.Kzg.FrInverse.ARM64 (Restoration released)

private theorem loop_restoration {base : Word} {s u v : State} {order : Nat}
    (c : Invocation base s order) (loop : LoopResult base u v order 1)
    (stack : u.sp = locals s) (ptr : u.readReg64 .x19 = s.readReg64 .x0)
    (stored : ∀ p, (savedRegisters s).Contains p → u.mem.cells p = (frameMem s 96).cells p)
    {events : List Crypto.ARM64.Imported.InstructionObservation} (path : LinkedExecution (imageAt base) s events v) :
    Restoration s (released v) := by
  apply epilogue_ready c path (loop.stack.trans stack)
  intro p member
  have inStack := regionSlice_inside _ _ _ c.frameValid (by change 224 + 96 ≤ 320; decide) p member
  have notOutput : ¬(outputRegion (u.readReg64 .x19) order).Contains p := by
    rw [ptr]
    exact fun hit => c.localSeparate p ⟨inStack, hit⟩
  exact (loop.frame p notOutput).trans (stored p member)

set_option maxHeartbeats 1500000 in
theorem paired_with_returns {base : Word} {s t : State} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order) (stack : s.sp = t.sp)
    (destination : s.readReg64 .x0 = t.readReg64 .x0)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v events, events.length ≤ stepBound order ∧
      LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      u.pc = s.readReg64 .lr ∧ v.pc = t.readReg64 .lr := by
  obtain ⟨k, lower, upper, rfl⟩ := a.publicOrder
  have orderBound : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lower
  have machineBound : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) upper
  obtain ⟨ga, aSetup⟩ := setup a lower upper
  obtain ⟨gb, bSetup⟩ := setup b lower upper
  obtain ⟨setupTrace, setupLength, setupA, setupB⟩ := setup_paired a b lower upper stack aSetup bSetup
  obtain ⟨wa, aRoot, powerA⟩ := root_value a aSetup
  obtain ⟨wb, bRoot, powerB⟩ := root_value b bSetup
  have rootStack : locals s = locals t := congrArg (· - 160#64) stack
  have genStack : ga.sp = gb.sp := aSetup.stack.trans (rootStack.trans bSetup.stack.symm)
  have rootCodeA := a.loaded .roots (.inl rfl)
  have rootCodeB := b.loaded .roots (.inl rfl)
  obtain ⟨rootTrace, rootLength, rootA, rootB⟩ :=
    root_power_paired powerA powerB aSetup.pc bSetup.pc aSetup.live bSetup.live genStack
      (setupA.keeps_code rootCodeA) (setupB.keeps_code rootCodeB)
  obtain ⟨ia, _, readyA, stackA, destA, savedA, readA, firstA⟩ :=
    initial_iteration a aRoot orderBound machineBound
  obtain ⟨ib, _, readyB, stackB, destB, savedB, readB, firstB⟩ :=
    initial_iteration b bRoot orderBound machineBound
  have firstEq := first_events aRoot.pc bRoot.pc (aRoot.stack.trans (rootStack.trans bRoot.stack.symm))
    (aRoot.outPointer.trans (destination.trans bRoot.outPointer.symm)) readA readB
  rw [← firstEq] at firstB
  obtain ⟨loopEndA, loopA⟩ := run_loop readyA
  obtain ⟨loopEndB, loopB⟩ := run_loop readyB
  have related : SameLoopInputs ia ib :=
    ⟨stackA.trans (rootStack.trans stackB.symm), destA.trans (destination.trans destB.symm)⟩
  obtain ⟨loopTrace, loopLength, tableA, tableB⟩ := loop_paired readyA readyB related loopA loopB
  have walkA := (((setupA.append rootA).append firstA).append tableA)
  have walkB := (((setupB.append rootB).append firstB).append tableB)
  have restoreA := loop_restoration a loopA stackA destA savedA walkA
  have restoreB := loop_restoration b loopB stackB destB savedB walkB
  have finA := finish_path restoreA loopA.pc loopA.live (walkA.keeps_code rootCodeA)
  have finB := finish_path restoreB loopB.pc loopB.live (walkB.keeps_code rootCodeB)
  have lastEq := finish_events restoreA restoreB (loopA.pc.trans loopB.pc.symm)
    (loopA.stack.trans (related.1.trans loopB.stack.symm)) link
  have lastB := finB.canonical
  rw [← lastEq] at lastB
  refine ⟨_, _, _, ?_, walkA.append finA.canonical, walkB.append lastB, finA.pc, finB.pc⟩
  simp only [List.length_append, decodedEvents_length, loopLength, stepBound,
    show setFirst.length = 8 from rfl, show finishCode.length = 8 from rfl]
  omega

end Crypto.Kzg.RootsOfUnity.ARM64
