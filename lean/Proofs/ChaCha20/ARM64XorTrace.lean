import Proofs.ChaCha20.ARM64XorIterationTrace
import Proofs.ChaCha20.ARM64XorPath

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

theorem Replay.same_events {base : Address} {s a b : Arm64.State} {code : List Arm64.Instr}
    {x y : List InstructionObservation} (left : Replay base s code x a) (right : Replay base s code y b) :
    x = y := by
  induction left generalizing b y with
  | nil => cases right; rfl
  | step _ _ _ ih =>
    cases right with
    | step _ _ later => exact congrArg (List.cons _) (ih later)

private theorem guard_ready {base : Address} {s : Arm64.State} (entry : StreamEntry s)
    (pc : s.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x38))
    (image : (program base).CodeLoaded s.mem) :
    ∃ observations, Replay base s inputGuard observations (runDecoded inputGuard s) ∧
      (program base).CodeLoaded (runDecoded inputGuard s).mem := by
  apply fragment_replay xor_fragments.2.1 pc image
  rw [guard_effect]
  exact entry.block.live

private theorem guard_agrees {base : Address} {s t : Arm64.State} {x y : List InstructionObservation}
    (same : SameStreamState s t)
    (a : Replay base s inputGuard x (runDecoded inputGuard s))
    (b : Replay base t inputGuard y (runDecoded inputGuard t)) : x = y := by
  have eq := control_observation_eq (.cbz .W64 false .x24 120#64) s t
    (by decide +kernel) same.pc same.stack same.count
  change Replay base s [_] x _ at a
  change Replay base t [_] y _ at b
  cases a with
  | step _ _ tail =>
    cases b with
    | step _ _ rest =>
      cases tail
      cases rest
      exact congrArg (fun e => [e]) eq

private theorem after_guard {s t : Arm64.State} (agree : SameStreamState s t) :
    SameStreamState (runDecoded inputGuard s) (runDecoded inputGuard t) := by
  rw [guard_effect, guard_effect]
  refine ⟨?_, agree.stack, agree.key, agree.nonce, agree.source, agree.target, agree.count⟩
  rw [pc_set_pc, pc_set_pc, agree.pc, agree.length]

private theorem advance_agrees {base : Address} {s t : Arm64.State} {x y : List InstructionObservation}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : Replay base s backToInputGuard x (runDecoded backToInputGuard s))
    (b : Replay base t backToInputGuard y (runDecoded backToInputGuard t)) : x = y := by
  let head := backToInputGuard.take 3
  let branch := Arm64.Instr.b (-84#64)
  have list : backToInputGuard = head ++ [branch] := rfl
  rw [list] at a b
  obtain ⟨_, _, sa, first, last⟩ := a.split head
  obtain ⟨_, _, sb, initial, final⟩ := b.split head
  obtain ⟨prefixEq, nextPC, nextSP⟩ := straight_observations first initial (by decide +kernel) pc sp
  have eq := control_observation_eq branch _ _ (by decide +kernel) nextPC nextSP trivial
  rw [sa, sb, prefixEq]
  cases last with
  | step _ _ tail =>
    cases final with
    | step _ _ rest =>
      cases tail
      cases rest
      exact congrArg (fun e => _ ++ [e]) eq

private theorem next_same {s t a b : Arm64.State} (same : SameStreamState s t)
    (left : NextChunk s a) (right : NextChunk t b) : SameStreamState a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left.pc, right.pc, same.pc]
  · rw [left.stack, right.stack, same.stack]
  · rw [left.key, right.key, same.key]
  · rw [left.nonce, right.nonce, same.nonce]
  · rw [left.source, right.source, same.source]
  · rw [left.target, right.target, same.target]
  · apply BitVec.eq_of_toNat_eq
    change remainingBytes a = remainingBytes b
    rw [left.count, right.count, same.length]

attribute [local irreducible] runDecoded runIteration runChunks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8600000 in
theorem chunks_public_replay {base : Address} (n : Nat) (s t : Arm64.State)
    (same : SameStreamState s t) (fuel : n = (remainingBytes s + 63) / 64)
    (left : StreamEntry s) (right : StreamEntry t)
    (pc : s.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x38))
    (imageS : (program base).CodeLoaded s.mem) (imageT : (program base).CodeLoaded t.mem) :
    ∃ observations, Replay base s (chunksPath n s) observations (runChunks n s) ∧
      Replay base t (chunksPath n t) observations (runChunks n t) := by
  induction n generalizing s t with
  | zero =>
    obtain ⟨_, a, _⟩ := guard_ready left pc imageS
    obtain ⟨_, b, _⟩ := guard_ready right (same.pc.symm.trans pc) imageT
    have eq := guard_agrees same a b
    rw [← eq] at b
    simp only [chunksPath, runChunks]
    exact ⟨_, a, b⟩
  | succ n ih =>
    obtain ⟨_, a, codeA⟩ := guard_ready left pc imageS
    obtain ⟨_, b, codeB⟩ := guard_ready right (same.pc.symm.trans pc) imageT
    have eq := guard_agrees same a b
    rw [← eq] at b
    let sa := runDecoded inputGuard s
    let tb := runDecoded inputGuard t
    have agree : SameStreamState sa tb := after_guard same
    have nonempty : 0 < remainingBytes s := by omega
    have shapeS : sa = s.setPC (s.pc + 4#64) := by
      change runDecoded inputGuard s = _
      rw [guard_effect, if_neg (by omega)]
    have shapeT : tb = t.setPC (t.pc + 4#64) := by
      change runDecoded inputGuard t = _
      rw [guard_effect, ← same.length, if_neg (by omega)]
    have sizeS : remainingBytes sa = remainingBytes s := by rw [shapeS]; rfl
    have entryA : StreamEntry sa := by rw [shapeS]; exact guard_pc s _ left
    have entryB : StreamEntry tb := by rw [shapeT]; exact guard_pc t _ right
    have posA : sa.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x3c) := by
      rw [shapeS, pc_set_pc, pc]
      simp [xorBodyOffset, xorOffset, BitVec.add_assoc]
    have stepA := entryA.iteration (by omega)
    have stepB := entryB.iteration (by rwa [← agree.length, sizeS])
    obtain ⟨_, iterA, loadedA⟩ := iteration_replay sa stepA posA codeA
    obtain ⟨_, iterB, loadedB⟩ := iteration_replay tb stepB (agree.pc.symm.trans posA) codeB
    have trace := iteration_public_trace agree stepA stepB posA codeA codeB iterA iterB
    rw [← trace] at iterB
    rw [chunksPath, chunksPath, runChunks, runChunks]
    by_cases full : 64 ≤ remainingBytes s
    · have rightFull : 64 ≤ remainingBytes t := same.length ▸ full
      rw [if_pos full, if_pos rightFull, if_pos full, if_pos rightFull]
      have resultA := iteration_effect sa stepA
      have resultB := iteration_effect tb stepB
      have resultPC : (runIteration sa).pc = (runIteration tb).pc := by
        rw [resultA.pc, resultB.pc, agree.pc, agree.length]
      have atAdvance : (runIteration sa).pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x80) := by
        rw [resultA.pc, posA, sizeS, if_pos full]
        simp [xorBodyOffset, xorOffset, BitVec.add_assoc]
      have nextA := next_chunk sa (sizeS.symm ▸ full) entryA
      have nextB := next_chunk tb (agree.length ▸ (sizeS.symm ▸ full)) entryB
      obtain ⟨_, joinA, imageA⟩ := fragment_replay xor_fragments.2.2.2.2.2.1 atAdvance loadedA
        (nextA.live.trans entryA.block.live)
      obtain ⟨_, joinB, imageB⟩ := fragment_replay xor_fragments.2.2.2.2.2.1
        (resultPC.symm.trans atAdvance) loadedB (nextB.live.trans entryB.block.live)
      have shared := advance_agrees resultPC (resultA.stack.trans (agree.stack.trans resultB.stack.symm)) joinA joinB
      rw [← shared] at joinB
      have nextPC : (runDecoded backToInputGuard (runIteration sa)).pc =
          base + BitVec.ofNat 64 (xorBodyOffset + 0x38) := by
        rw [nextA.pc, posA]
        simp [xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      have less : n = (remainingBytes (runDecoded backToInputGuard (runIteration sa)) + 63) / 64 := by
        rw [nextA.count, sizeS]
        omega
      obtain ⟨_, continueA, continueB⟩ := ih _ _ (next_same agree nextA nextB) less
        (entryA.advance nextA (sizeS.symm ▸ full) resultA)
        (entryB.advance nextB (agree.length ▸ (sizeS.symm ▸ full)) resultB) nextPC imageA imageB
      exact ⟨_, (a.append iterA).append (joinA.append continueA),
        (b.append iterB).append (joinB.append continueB)⟩
    · have rightPartial : ¬64 ≤ remainingBytes t := same.length ▸ full
      rw [if_neg full, if_neg rightPartial, if_neg full, if_neg rightPartial, List.append_nil, List.append_nil]
      exact ⟨_, a.append iterA, b.append iterB⟩

end Crypto.ChaCha20.ARM64
