import Proofs.ChaCha20.ARM64StreamResult
import Proofs.ChaCha20.ARM64Scheduling

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

theorem Replay.local_steps {base : Address} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (trace : Replay base s code obs out)
    (allowed : code.all localInstruction = true) : Arm64.Steps (program base) s out := by
  induction trace with
  | nil => exact .refl _
  | @step s out i tail obs ready fetched _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, localInstruction, Bool.or_eq_true, decide_eq_true_eq] at allowed
    have same : (program base).evalInst i s = execute i s := by
      rcases allowed.1 with permitted | rfl
      · cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at permitted <;> rfl
      · rfl
    refine .step (.exec ready fetched) ?_
    rw [same]
    exact ih allowed.2

attribute [local irreducible] runDecoded runIterationBlock runCopy

set_option maxHeartbeats 3000000 in
theorem nested_replay {base : Address} (s : Arm64.State) (entry : IterationBlockEntry s)
    (pc : s.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x3c))
    (image : (program base).CodeLoaded s.mem) :
    ∃ obs, Replay base s (blockArgs ++ [callBlock] ++ blockPath) obs (runIterationBlock s) ∧
      (program base).CodeLoaded (runIterationBlock s).mem := by
  let args := runDecoded blockArgs s
  have ready : args.status = .Running := by
    change (runDecoded blockArgs s).status = _
    rw [block_args_effect _ entry.aligned entry.counterWrite]
    exact entry.live
  have atCall : args.pc = base + BitVec.ofNat 64 blockCallSite := by
    change (runDecoded blockArgs s).pc = _
    rw [block_args_effect _ entry.aligned entry.counterWrite]
    change s.pc + 20#64 = _
    rw [pc]
    simp [blockCallSite, xorBodyOffset, xorOffset, BitVec.add_assoc]
  obtain ⟨argEvents, argumentPath, loadedArgs⟩ :=
    fragment_replay xor_fragments.2.2.1 pc image ready
  have op := fetch_loaded loadedArgs atCall (by decide) xor_fragments.2.2.2.1
  let entered := execute callBlock args
  have entryBlock : BlockEntry entered := iteration_block_entry s entry
  have blockPC : entered.pc = base := (block_target args atCall).1
  have loadedBlock : (program base).CodeLoaded entered.mem := by
    have memory : entered.mem = args.mem := by
      change (execute callBlock args).mem = _
      rw [enter_block]
      rfl
    rw [memory]
    exact loadedArgs
  obtain ⟨blockEvents, blockPathProof⟩ := block_replay entered entryBlock blockPC loadedBlock
  have callPath : Replay base args [callBlock] [instructionObservation callBlock args] entered :=
    .step ready op (.nil entered entryBlock.live)
  have value : runIterationBlock s = runBlock entered := by rw [runIterationBlock]; rfl
  rw [value]
  exact ⟨_, (argumentPath.append callPath).append blockPathProof,
    blockPathProof.loaded_after block_path_permitted loadedBlock⟩

def iterationPath (s : Arm64.State) : List Arm64.Instr :=
  (blockArgs ++ [callBlock] ++ blockPath) ++ nextSlice ++ initIndex ++
    copyPath (selectWidth s) (transferCount s)

private theorem init_effect (s : Arm64.State) :
    runDecoded initIndex s = (s.writeReg64 .x9 0#64).advancePC := by
  simp [initIndex, runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg]

set_option maxHeartbeats 4500000 in
theorem iteration_replay {base : Address} (s : Arm64.State) (entry : IterationEntry s)
    (pc : s.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x3c))
    (image : (program base).CodeLoaded s.mem) :
    ∃ obs, Replay base s (iterationPath s) obs (runIteration s) ∧
      (program base).CodeLoaded (runIteration s).mem := by
  let padded := runIterationBlock s
  let select := runDecoded nextSlice padded
  let start := copyStartState padded
  have block : IterationBlockResult s padded := iteration_block s entry.block
  have choice := choose_chunk padded
  change start.sp = _ ∧ start.mem = _ ∧ start.status = _ ∧ start.readReg64 .x9 = _ ∧
    start.pc = _ ∧ _ at choice
  have count : remainingBytes padded = remainingBytes s := xorNV_count block.saves
  have after : padded.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x54) := by
    rw [block.returns, pc]
    simp [xorBodyOffset, xorOffset, BitVec.add_assoc]
  have setupEq : start = (select.writeReg64 .x9 0#64).advancePC := by
    unfold start copyStartState
    exact init_effect select
  have readyStart : start.status = .Running := choice.2.2.1.trans (block.running.trans entry.block.live)
  have readySelect : select.status = .Running := by
    rw [setupEq] at readyStart
    exact readyStart
  obtain ⟨_, nested, keep⟩ := nested_replay s entry.block pc image
  obtain ⟨_, route, keep2⟩ := fragment_replay xor_fragments.2.2.2.2.1 after keep readySelect
  have pos : start.pc = select.pc + 4#64 := by rw [setupEq]; rfl
  have selectPC : select.pc = base + BitVec.ofNat 64
      (xorBodyOffset + if 64 ≤ remainingBytes s then 0x60 else 0x90) := by
    have eq := choice.2.2.2.2.1
    rw [pos, after, count] at eq
    apply (BitVec.add_right_inj 4#64).mp
    rw [BitVec.add_comm 4#64 select.pc, eq]
    rw [BitVec.add_comm 4#64 (base + BitVec.ofNat 64
      (xorBodyOffset + if 64 ≤ remainingBytes s then 0x60 else 0x90))]
    by_cases h : 64 ≤ remainingBytes s <;> simp [h, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have initKnown : checkFragment (xorBodyOffset + if 64 ≤ remainingBytes s then 0x60 else 0x90) initIndex = true := by
    by_cases h : 64 ≤ remainingBytes s
    · simpa only [if_pos h] using init_index_decoded.1
    · simpa only [if_neg h] using init_index_decoded.2
  obtain ⟨_, index, keep3⟩ := fragment_replay initKnown selectPC keep2 readyStart
  have copyPC : start.pc = base + BitVec.ofNat 64 (selectWidth s).start := by
    rw [pos, selectPC]
    by_cases h : 64 ≤ remainingBytes s <;> simp [h, selectWidth, CopyWidth.start, xorBodyOffset, xorOffset, BitVec.add_assoc]
  obtain ⟨_, copy, keep4⟩ := copy_replay (iteration_copy s entry) copyPC readyStart keep3
  exact ⟨_, ((nested.append route).append index).append copy, keep4⟩

end Crypto.ChaCha20.ARM64
