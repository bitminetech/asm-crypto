import Proofs.ChaCha20.ARM64XorCallTrace

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

theorem SameStreamState.length {s t : Arm64.State} (same : SameStreamState s t) :
    remainingBytes s = remainingBytes t := congrArg BitVec.toNat same.count

theorem SameStreamState.block {s t left right : Arm64.State} (same : SameStreamState s t)
    (a : IterationBlockResult s left) (b : IterationBlockResult t right) : SameStreamState left right := by
  refine ⟨a.returns.trans ((congrArg (· + 24#64) same.pc).trans b.returns.symm),
    a.stack.trans (same.stack.trans b.stack.symm), ?_, ?_, ?_, ?_, ?_⟩
  · exact (xorNV_read a.saves 1).trans (same.key.trans (xorNV_read b.saves 1).symm)
  · exact (xorNV_read a.saves 2).trans (same.nonce.trans (xorNV_read b.saves 2).symm)
  · exact (xorNV_read a.saves 4).trans (same.source.trans (xorNV_read b.saves 4).symm)
  · exact (xorNV_read a.saves 5).trans (same.target.trans (xorNV_read b.saves 5).symm)
  · exact (xorNV_read a.saves 6).trans (same.count.trans (xorNV_read b.saves 6).symm)

private def selectionPrefix := nextSlice.take 2
private def selectionBranch := Arm64.Instr.bCond .CC 52#64

private theorem choice_flags {s t : Arm64.State} (count : s.readReg64 .x24 = t.readReg64 .x24) :
    (runDecoded selectionPrefix s).pstate = (runDecoded selectionPrefix t).pstate := by
  simp (config := { decide := true }) [selectionPrefix, nextSlice, runDecoded, execute, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg32, Arm64.State.writeReg32, Arm64.Reg.x21, Arm64.Reg.x24, count]

private theorem singleton_observation {base : Address} {s t out other : Arm64.State} {i : Arm64.Instr}
    {x y : List InstructionObservation} (left : Replay base s [i] x out) (right : Replay base t [i] y other)
    (agrees : instructionObservation i s = instructionObservation i t) : x = y := by
  cases left with
  | step _ _ ending =>
    cases right with
    | step _ _ finish =>
      cases ending
      cases finish
      exact congrArg (fun i => [i]) agrees

private theorem selection_trace {base : Address} {s t : Arm64.State} (same : SameStreamState s t)
    {x y : List InstructionObservation}
    (a : Replay base s nextSlice x (runDecoded nextSlice s))
    (b : Replay base t nextSlice y (runDecoded nextSlice t)) :
    x = y ∧ (runDecoded nextSlice s).pc = (runDecoded nextSlice t).pc ∧
    (runDecoded nextSlice s).sp = (runDecoded nextSlice t).sp := by
  have shape : nextSlice = selectionPrefix ++ [selectionBranch] := rfl
  rw [shape] at a b
  obtain ⟨prefixA, branchA, splitA, startA, endA⟩ := a.split selectionPrefix
  obtain ⟨prefixB, branchB, splitB, startB, endB⟩ := b.split selectionPrefix
  obtain ⟨prefixEq, pc, sp⟩ := straight_observations startA startB (by decide +kernel) same.pc same.stack
  have compared : instructionObservation selectionBranch (runDecoded selectionPrefix s) =
      instructionObservation selectionBranch (runDecoded selectionPrefix t) := by
    apply control_observation_eq _ _ _ (by decide +kernel) pc sp
    exact choice_flags same.count
  refine ⟨?_, ?_, ?_⟩
  · rw [splitA, splitB, prefixEq, singleton_observation endA endB compared]
  · rw [shape, run_append, run_append]
    exact congrArg InstructionObservation.nextPC compared
  · rw [shape, run_append, run_append]
    exact congrArg InstructionObservation.nextSP compared

private theorem copy_start_public {s t : Arm64.State} (same : SameStreamState s t) :
    SameCopyState (copyStartState s) (copyStartState t) := by
  have a := choose_chunk s
  have b := choose_chunk t
  have x (i : Fin 12) (other : i.val ≠ 3) (p : Arm64.State) :
      (incrementCounterState p).readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
        p.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) := by
    have distinct : ∀ j : Fin 12, j.val ≠ 3 → BitVec.ofNat 5 (18 + j.val) ≠ 21#5 ∧
      BitVec.ofNat 5 (18 + j.val) ≠ 31#5 := by decide +kernel
    simp [incrementCounterState, Arm64.State.writeReg32, Arm64.Reg.x21, (distinct i other).1, (distinct i other).2]
  have unchanged (i : Fin 12) (other : i.val ≠ 3) :
      ((copyStartState s).readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
        s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) ∧
      ((copyStartState t).readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
        t.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) :=
    ⟨(xorNV_read a.2.2.2.2.2 i).trans (x i other s), (xorNV_read b.2.2.2.2.2 i).trans (x i other t)⟩
  refine ⟨?_, a.1.trans (same.stack.trans b.1.symm),
    a.2.2.2.1.trans b.2.2.2.1.symm, ?_, ?_, ?_⟩
  · rw [a.2.2.2.2.1, b.2.2.2.2.1, same.pc, same.length]
  · exact (unchanged 4 (by decide)).1.trans (same.source.trans (unchanged 4 (by decide)).2.symm)
  · exact (unchanged 5 (by decide)).1.trans (same.target.trans (unchanged 5 (by decide)).2.symm)
  · exact (unchanged 6 (by decide)).1.trans (same.count.trans (unchanged 6 (by decide)).2.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
theorem iteration_public_trace {base : Address} {s t : Arm64.State}
    (same : SameStreamState s t) (entryS : IterationEntry s) (entryT : IterationEntry t)
    (pc : s.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x3c))
    (loaded : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    {obsS obsT : List InstructionObservation}
    (a : Replay base s (iterationPath s) obsS (runIteration s))
    (b : Replay base t (iterationPath t) obsT (runIteration t)) : obsS = obsT := by
  let nested := blockArgs ++ [callBlock] ++ blockPath
  let common := copyPath (selectWidth s) (transferCount s)
  have shapeS : iterationPath s = nested ++ (nextSlice ++ (initIndex ++ common)) := by
    simp only [iterationPath, List.append_assoc]
    rfl
  have shapeT : iterationPath t = nested ++ (nextSlice ++ (initIndex ++ common)) := by
    simp only [iterationPath, selectWidth, transferCount, ← same.length, List.append_assoc]
    rfl
  rw [shapeS] at a
  rw [shapeT] at b
  obtain ⟨_, _, splitS, callS, restS⟩ := a.split nested
  obtain ⟨_, _, splitT, callT, restT⟩ := b.split nested
  have endpoints {p q : Arm64.State} {code : List Arm64.Instr} {events : List InstructionObservation}
      (path : Replay base p code events q) : runDecoded code p = q := by
    induction path <;> first | rfl | assumption
  obtain ⟨_, resultS, _⟩ := nested_replay s entryS.block pc loaded
  obtain ⟨_, resultT, _⟩ := nested_replay t entryT.block (same.pc.symm.trans pc) loadedT
  have sCall : runDecoded nested s = runIterationBlock s := endpoints resultS
  have tCall : runDecoded nested t = runIterationBlock t := endpoints resultT
  rw [sCall] at callS restS
  rw [tCall] at callT restT
  have invoke := nested_public_trace same entryS.block entryT.block pc loaded callS callT
  have ready := same.block (iteration_block s entryS.block) (iteration_block t entryT.block)
  obtain ⟨_, _, selectS, routeS, tailS⟩ := restS.split nextSlice
  obtain ⟨_, _, selectT, routeT, tailT⟩ := restT.split nextSlice
  have selected := selection_trace ready routeS routeT
  obtain ⟨_, _, indexS, resetS, copyS⟩ := tailS.split initIndex
  obtain ⟨_, _, indexT, resetT, copyT⟩ := tailT.split initIndex
  have compare := straight_observations resetS resetT (by decide +kernel)
    selected.2.1 selected.2.2
  have both : SameCopyState (copyStartState (runIterationBlock s)) (copyStartState (runIterationBlock t)) :=
    copy_start_public ready
  have eq := (copy_public_trace _ _ copyS copyT both).1
  rw [splitS, splitT, invoke, selectS, selectT, selected.1, indexS, indexT, compare.1, eq]

end Crypto.ChaCha20.ARM64
