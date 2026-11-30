import Proofs.ChaCha20.ARM64XorReplay
import Proofs.ChaCha20.ARM64XorReference

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)

def chunksPath : Nat → Arm64.State → List Arm64.Instr
  | 0, _ => inputGuard
  | n + 1, s =>
    let ready := runDecoded inputGuard s
    let done := runIteration ready
    inputGuard ++ iterationPath ready ++ (if 64 ≤ remainingBytes s then
      backToInputGuard ++ chunksPath n (runDecoded backToInputGuard done) else [])

attribute [local irreducible] runDecoded runIteration runChunks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem chunks_replay {base : Address} (fuel : Nat) (s : Arm64.State)
    (count : fuel = (remainingBytes s + 63) / 64) (entry : StreamEntry s)
    (pc : s.pc = base + BitVec.ofNat 64 (xorOffset + 0x38))
    (image : (program base).CodeLoaded s.mem) :
    ∃ obs, Replay base s (chunksPath fuel s) obs (runChunks fuel s) ∧
      (program base).CodeLoaded (runChunks fuel s).mem := by
  induction fuel generalizing s with
  | zero =>
    have ready : (runDecoded inputGuard s).status = .Running := by
      rw [guard_effect]
      exact entry.block.live
    rw [chunksPath, runChunks]
    exact fragment_replay xor_fragments.2.1 pc image ready
  | succ fuel ih =>
    have guard := guard_effect s
    have ready : (runDecoded inputGuard s).status = .Running := by rw [guard]; exact entry.block.live
    obtain ⟨events, first, loaded⟩ := fragment_replay xor_fragments.2.1 pc image ready
    let started := runDecoded inputGuard s
    let done := runIteration started
    have nonempty : 0 < remainingBytes s := by omega
    have state : started = s.setPC (s.pc + 4#64) := by
      change runDecoded inputGuard s = _
      rw [guard, if_neg (by omega)]
    have size : remainingBytes started = remainingBytes s := by rw [state]; rfl
    have atBody : started.pc = base + BitVec.ofNat 64 (xorOffset + 0x3c) := by
      rw [state, pc_set_pc, pc]
      simp [xorOffset, BitVec.add_assoc]
    have facts : StreamEntry started := by rw [state]; exact guard_pc s _ entry
    have oneStep := facts.iteration (by omega)
    obtain ⟨_, iteration, more⟩ := iteration_replay started oneStep atBody loaded
    have out : IterationResult started done := iteration_effect started oneStep
    rw [chunksPath, runChunks]
    by_cases full : 64 ≤ remainingBytes s
    · rw [if_pos full, if_pos full]
      let next := runDecoded backToInputGuard done
      have atAdvance : done.pc = base + BitVec.ofNat 64 (xorOffset + 0x7c) := by
        rw [out.pc, atBody, size, if_pos full]
        simp [xorOffset, BitVec.add_assoc]
      have info : NextChunk started next := next_chunk started (by omega) facts
      have nextLive := info.live.trans ready
      obtain ⟨_, join, newImage⟩ := fragment_replay xor_fragments.2.2.2.2.2.1 atAdvance more nextLive
      have nextPC : next.pc = base + BitVec.ofNat 64 (xorOffset + 0x38) := by
        rw [info.pc, atBody]
        simp [xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      have less : fuel = (remainingBytes next + 63) / 64 := by rw [info.count, size]; omega
      have nextEntry := facts.advance info (by omega) out
      obtain ⟨_, tail, final⟩ := ih next less nextEntry nextPC newImage
      exact ⟨_, (first.append iteration).append (join.append tail), final⟩
    · rw [if_neg full, if_neg full, List.append_nil]
      exact ⟨_, first.append iteration, more⟩

def xorPath (s : Arm64.State) : List Arm64.Instr :=
  let start := streamSetup s
  xorSetup ++ chunksPath ((remainingBytes start + 63) / 64) start ++ xorExit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3300000 in
theorem xor_replay {base : Address} (s : Arm64.State) (entry : XorEntry s)
    (pc : s.pc = base + BitVec.ofNat 64 xorOffset) (loaded : (program base).CodeLoaded s.mem) :
    ∃ obs, Replay base s (xorPath s) obs (runXor s) := by
  let start := streamSetup s
  let n := (remainingBytes start + 63) / 64
  let done := runChunks n start
  have setup : runDecoded xorSetup s = start :=
    xor_setup_effect s entry.aligned entry.frameAligned entry.savesWritable
  have firstLive : (runDecoded xorSetup s).status = .Running := by rw [setup]; exact entry.stream.block.live
  obtain ⟨_, opening, afterPrefix⟩ := fragment_replay xor_fragments.1 pc loaded firstLive
  rw [setup] at opening afterPrefix
  have guardPC : start.pc = base + BitVec.ofNat 64 (xorOffset + 0x38) := by
    change s.pc + 28#64 + 28#64 = _
    rw [pc]
    simp [xorOffset, BitVec.add_assoc]
  obtain ⟨_, body, afterBody⟩ := chunks_replay n start rfl entry.stream guardPC afterPrefix
  have report : StreamResult start done := stream_body n start rfl entry.stream
  have atExit : done.pc = base + BitVec.ofNat 64 (xorOffset + 0xac) := by
    rw [report.pc, guardPC]
    simp [xorOffset, BitVec.add_assoc]
  have finalLive : (runDecoded xorExit done).status = .Running := by
    have effect := (xor_serial s entry).status
    change (runDecoded xorExit (runChunks _ (runDecoded xorSetup s))).status = _ at effect
    rw [setup] at effect
    exact effect
  obtain ⟨_, finale, _⟩ := fragment_replay xor_fragments.2.2.2.2.2.2 atExit afterBody finalLive
  have shape : runXor s = runDecoded xorExit done := by rw [runXor, setup]
  rw [shape]
  exact ⟨_, (opening.append body).append finale⟩

private theorem local_only_copy (w : CopyWidth) (n : Nat) :
    (copyPath w n).all localInstruction = true := by
  have ordinary := fragment_permitted w.fragment
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [copyPath, List.replicate_succ, List.flatten_cons, List.all_append,
      permitted_list_is_local _ ordinary, Bool.true_and] using ih

private theorem copy_length (w : CopyWidth) (n : Nat) : (copyPath w n).length = 7 * n := by
  have width : w.code.length = 7 := by cases w <;> decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyPath, List.replicate_succ, List.flatten_cons, List.length_append, width] at *
    omega

private theorem local_iteration (s : Arm64.State) : (iterationPath s).all localInstruction = true := by
  have first := fragment_permitted xor_fragments.2.2.1
  have next := fragment_permitted xor_fragments.2.2.2.2.1
  have init := fragment_permitted init_index_decoded.1
  have call : localInstruction callBlock = true := by decide +kernel
  simp only [iterationPath, List.all_append, List.all_cons, List.all_nil, call, Bool.and_true,
    permitted_list_is_local _ first, permitted_list_is_local _ block_path_permitted,
    permitted_list_is_local _ next, permitted_list_is_local _ init, local_only_copy]

private theorem length_iteration (s : Arm64.State) : (iterationPath s).length ≤ 1507 := by
  have bounded : transferCount s ≤ 64 := by
    unfold transferCount
    split <;> omega
  have args : blockArgs.length = 4 := by decide +kernel
  have control : nextSlice.length = 3 := by decide +kernel
  have ix : initIndex.length = 1 := by decide +kernel
  simp only [iterationPath, List.length_append, args, block_path_bound, control, ix, copy_length,
    List.length_cons, List.length_nil]
  omega

private theorem local_chunks (n : Nat) (s : Arm64.State) : (chunksPath n s).all localInstruction = true := by
  have guard := permitted_list_is_local _ (fragment_permitted xor_fragments.2.1)
  have advance := permitted_list_is_local _ (fragment_permitted xor_fragments.2.2.2.2.2.1)
  induction n generalizing s with
  | zero => exact guard
  | succ n ih =>
    rw [chunksPath]
    by_cases full : 64 ≤ remainingBytes s <;>
      simp [full, List.all_append, guard, local_iteration, advance, ih]

private theorem length_chunks (n : Nat) (s : Arm64.State) : (chunksPath n s).length ≤ 1 + 1512 * n := by
  have guard : inputGuard.length = 1 := by decide +kernel
  have advance : backToInputGuard.length = 4 := by decide +kernel
  induction n generalizing s with
  | zero => simp [chunksPath, guard]
  | succ n ih =>
    rw [chunksPath]
    have body := length_iteration (runDecoded inputGuard s)
    by_cases full : 64 ≤ remainingBytes s
    · have tail := ih (runDecoded backToInputGuard (runIteration (runDecoded inputGuard s)))
      simp only [if_pos full, List.length_append, guard, advance]
      omega
    · simp only [if_neg full, List.length_append, guard, List.length_nil]
      omega

theorem xor_path_allowed (s : Arm64.State) : (xorPath s).all localInstruction = true := by
  have first := permitted_list_is_local _ (fragment_permitted xor_fragments.1)
  have last := permitted_list_is_local _ (fragment_permitted xor_fragments.2.2.2.2.2.2)
  simp [xorPath, List.all_append, first, last, local_chunks]

theorem xor_path_bound (s : Arm64.State) :
    (xorPath s).length ≤ 23 + 1512 * ((remainingBytes (streamSetup s) + 63) / 64) := by
  have first : xorSetup.length = 14 := by decide +kernel
  have last : xorExit.length = 8 := by decide +kernel
  have body := length_chunks ((remainingBytes (streamSetup s) + 63) / 64) (streamSetup s)
  simp only [xorPath, List.length_append, first, last]
  omega

theorem xor_native {base : Address} (s : Arm64.State) (entry : XorEntry s)
    (pc : s.pc = base + BitVec.ofNat 64 xorOffset) (loaded : (program base).CodeLoaded s.mem) :
    Arm64.Steps (program base) s (runXor s) := by
  obtain ⟨_, replay⟩ := xor_replay s entry pc loaded
  exact replay.local_steps (xor_path_allowed s)

private theorem same_buffer (a b : Arm64.Memory) (p : Address) (n : Nat)
    (agree : ∀ i < n, a.cells (atByte p i) = b.cells (atByte p i)) :
    memoryBuffer a p n = memoryBuffer b p n := by
  have bytes : readBytes a p n = readBytes b p n := by
    apply Vector.ext
    intro i hi
    have cell := agree i hi
    simp only [atByte] at cell
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, cell]
  rw [memoryBuffer, memoryBuffer, bytes]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem xor_concurrent {base : Address} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (s : Arm64.State) (entry : XorEntry s)
    (keyAway : inputDisjoint s (s.readReg64 .x0) 32)
    (nonceAway : inputDisjoint s (s.readReg64 .x1) 12)
    (sourceAway : inputDisjoint s (s.readReg64 .x3) (s.readReg64 .x5).toNat)
    (pc : s.pc = base + BitVec.ofNat 64 xorOffset)
    (loaded : (program base).CodeLoaded s.mem) (permissions : ScopedPermissions scope s.mem)
    (target : ∀ i < (s.readReg64 .x5).toNat, scope.protected (atByte (s.readReg64 .x4) i)) :
    ∃ out obs, ScheduledExecution base env tick s obs out ∧
      obs.length ≤ 23 + 1512 * ((remainingBytes (streamSetup s) + 63) / 64) ∧
      (∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) ∧
      Crypto.Reference.chacha20Xor (readBytes s.mem (s.readReg64 .x0) 32)
        (UInt32.ofBitVec (s.readReg32 .x2)) (readBytes s.mem (s.readReg64 .x1) 12)
        (memoryBuffer s.mem (s.readReg64 .x3) (s.readReg64 .x5).toNat) =
          .ok (memoryBuffer out.mem (s.readReg64 .x4) (s.readReg64 .x5).toNat) ∧
      out.sp = s.sp ∧ out.pc = s.readReg64 .lr ∧ out.status = .Running ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) := by
  obtain ⟨obs, execution⟩ := xor_replay s entry pc loaded
  have expect := xor_reference s entry keyAway nonceAway sourceAway
  have report := xor_serial s entry
  generalize h : runXor s = serial at execution expect report
  have permit := xor_path_allowed s
  obtain ⟨out, schedule, regs, memory⟩ :=
    execution.scheduled permit env permissions tick s rfl (fun _ _ => rfl)
  have addresses := execution.borrowed_accesses permit permissions
  refine ⟨out, obs, schedule, ?_, addresses, ?_, ?_, ?_, ?_, ?_⟩
  · rw [execution.event_count]
    exact xor_path_bound s
  · rw [← same_buffer serial.mem out.mem _ _ (fun i hi => memory _ (target i hi))]
    exact expect
  · exact (congrArg Arm64.State.sp regs).symm.trans report.stack
  · exact (congrArg Arm64.State.pc regs).symm.trans report.returns
  · exact (congrArg Arm64.State.status regs).symm.trans report.status
  · intro i
    have r := congrArg (fun cpu : Arm64.State => cpu.readReg64 (savedRegister i.val)) regs
    simp only [projection_read64] at r
    exact r.symm.trans (report.saved i)

end Crypto.ChaCha20.ARM64
