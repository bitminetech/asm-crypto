import Proofs.ChaCha20.X86WrapperEvents
import Proofs.ChaCha20.X86StreamCursor

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_pc)

private theorem live_ms {s : Cpu} (h : s.stopped = false) : s.ms = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

def copyInstructions (s : Cpu) : List Instr :=
  if streamLength s < 64 then copyPath .byte (streamLength s) else copyPath .word 8

theorem index_exec (s : Cpu) :
    execute [startIndex] (execute selectChunk (nestedBlock s)) = startChunk s := by
  unfold startChunk
  simp only [execute, List.foldl_cons, List.foldl_nil]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem iteration_observations (s : Cpu) (entry : IterationEntry s) :
    observations (iterationPath s) s =
      observations (blockArguments ++ [localBlockCall]) s ++
      observations blockPath (enterBlock s) ++
      observations selectChunk (nestedBlock s) ++
      observations [startIndex] (execute selectChunk (nestedBlock s)) ++
      observations (copyInstructions s) (startChunk s) := by
  unfold iterationPath copyInstructions
  have args : execute [localBlockCall] (execute blockArguments s) = enterBlock s := by
    unfold enterBlock
    simp only [execute, List.foldl_append]
  have block : execute blockPath (enterBlock s) = nestedBlock s := by
    unfold nestedBlock
    exact (block_path (enterBlock s) rfl (nested_admitted s entry.block).1).linked.executes
  simp only [List.append_assoc, observations_append, args, block, index_exec]

attribute [local irreducible] execute runCopy runBlock startChunk enterBlock nestedBlock runSlice runChunks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5700000 in
theorem iteration_public_trace {s t : Cpu} (same : StreamCursor s t) (a : IterationEntry s) (b : IterationEntry t) :
    observations (iterationPath s) s = observations (iterationPath t) t := by
  rw [iteration_observations s a, iteration_observations t b]
  have argA := call_effect s a.block.live a.block.target
  have argB := call_effect t b.block.live b.block.target
  have addresses : SameBlockAddresses (enterBlock s) (enterBlock t) := by
    rw [argA, argB]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [blockEntry, callTarget, same.pc]
    · simp (config := {decide := true}) [blockEntry, callRegisters, keyAddress, same.key]
    · simp (config := {decide := true}) [blockEntry, callRegisters, counterAddress, counterStack, same.stack]
    · simp (config := {decide := true}) [blockEntry, callRegisters, nonceAddress, same.nonce]
    · simp (config := {decide := true}) [blockEntry, callRegisters, outputAddress, same.stack]
    · simp [blockEntry, callStack, same.stack]
  have callee := block_public_trace addresses (nested_admitted s a.block).1 (nested_admitted t b.block).1
    (show (enterBlock s).rip = callTarget s from by rw [argA]; rfl)
  have nextA := nested_effect s a.block
  have nextB := nested_effect t b.block
  have after : (nestedBlock s).rip = (nestedBlock t).rip := by
    rw [nextA.returns, nextB.returns, callReturn, callReturn, same.pc]
  have selA := select_effect (nestedBlock s) nextA.live (by
    rw [nextA.returns]; simpa only [callReturn, BitVec.add_assoc] using a.tail)
  have selB := select_effect (nestedBlock t) nextB.live (by
    rw [nextB.returns]; simpa only [callReturn, BitVec.add_assoc] using b.tail)
  have count (x : Cpu) (entry : IterationEntry x) : streamLength (nestedBlock x) = streamLength x :=
    congrArg BitVec.toNat ((nested_effect x entry.block).keeps .r15 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
  have atIndex : (execute selectChunk (nestedBlock s)).rip = (execute selectChunk (nestedBlock t)).rip := by
    rw [selA.pc, selB.pc, after, count s a, count t b, same.count]
  have prepA := prepare_copy s a
  have prepB := prepare_copy t b
  have cursor : SameCopyCursor (startChunk s) (startChunk t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [prepA.pc, prepB.pc, same.pc, same.count]
    · rw [prepA.stack, prepB.stack, same.stack]
    · rw [prepA.input, prepB.input, same.source]
    · rw [prepA.output, prepB.output, same.target]
    · rw [prepA.count, prepB.count]
      exact BitVec.eq_of_toNat_eq same.count
    · rw [prepA.index, prepB.index]
  rw [call_events s (live_ms a.block.live), call_events t (live_ms b.block.live), same.pc, callStack, callStack, counterStack, counterStack,
    same.stack, callee, observations_blank selectChunk _ (by decide +kernel) (live_ms selA.live),
    observations_blank selectChunk _ (by decide +kernel) (live_ms selB.live), after,
    observations_blank [startIndex] _ (by decide +kernel) (by rw [index_exec]; exact live_ms prepA.live),
    observations_blank [startIndex] _ (by decide +kernel) (by rw [index_exec]; exact live_ms prepB.live), atIndex]
  unfold copyInstructions
  by_cases short : streamLength s < 64
  · have second : streamLength t < 64 := same.count ▸ short
    rw [if_pos short, if_pos second]
    have trace := copy_public_trace .byte (streamLength s) _ _ cursor
      (prepA.tail_entry a short) (same.count.symm ▸ prepB.tail_entry b second)
    rw [← same.count, trace.1]
  · have second : ¬streamLength t < 64 := same.count ▸ short
    rw [if_neg short, if_neg second,
      (copy_public_trace .word 8 _ _ cursor (prepA.word_entry a (by omega))
        (prepB.word_entry b (Nat.le_of_not_lt second))).1]

private theorem guard_observations {s t : Cpu} (same : StreamCursor s t) (a : StreamEntry s) (b : StreamEntry t) :
    observations inputGuard s = observations inputGuard t := by
  rw [observations_blank inputGuard _ (by decide +kernel) (live_ms (guard_effect s a.live a.code.exit).2.2.2),
    observations_blank inputGuard _ (by decide +kernel) (live_ms (guard_effect t b.live b.code.exit).2.2.2), same.pc]

theorem body_at_guard {base : Val} {s : Cpu} (entry : StreamEntry s) (positive : 0 < streamLength s)
    (pc : s.rip = atByte base (xorBodyOffset + 0x20)) :
    (execute inputGuard s).rip = atByte base (xorBodyOffset + 0x25) := by
  rw [(guard_effect s entry.live entry.code.exit).1, if_neg (Nat.ne_of_gt positive), pc]
  exact atByte_add _ _ 5

theorem chunk_events_tail (n : Nat) (s : Cpu) (short : streamLength s < 64) :
    observations (chunksPath (n + 1) s) s = observations inputGuard s ++
      observations (iterationPath (execute inputGuard s)) (execute inputGuard s) := by
  rw [chunksPath, if_pos short, List.append_nil, observations_append]

set_option maxRecDepth 16384 in
theorem chunk_events_full {base : Val} (n : Nat) (s : Cpu) (entry : StreamEntry s)
    (full : 64 ≤ streamLength s) (pc : s.rip = atByte base (xorBodyOffset + 0x20)) :
    observations (chunksPath (n + 1) s) s = observations inputGuard s ++
      observations (iterationPath (execute inputGuard s)) (execute inputGuard s) ++
      blankEvents advanceStream (copiedChunk s).rip ++
      observations (chunksPath n (advancedChunk s)) (advancedChunk s) := by
  have positive : 0 < streamLength s := by omega
  have stage := iteration_path (iteration_from_guard entry positive) (body_at_guard entry positive pc)
  have copied : execute (iterationPath (execute inputGuard s)) (execute inputGuard s) = copiedChunk s :=
    stage.executes
  have advanced : execute advanceStream (copiedChunk s) = advancedChunk s := by unfold advancedChunk; rfl
  have moved := advance_chunk s entry full
  have prefixRun (p : Cpu) (x y : List Instr) : execute (x ++ y) p = execute y (execute x p) := by
    simp only [execute, List.foldl_append]
  rw [chunksPath, if_neg (Nat.not_lt.mpr full), observations_append, observations_append, prefixRun, copied,
    observations_append, observations_blank _ _ (by decide +kernel) (live_ms moved.live), advanced]
  simp only [List.append_assoc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5200000 in
theorem chunks_public_trace {base : Val} (n : Nat) (s t : Cpu) (same : StreamCursor s t)
    (a : StreamEntry s) (b : StreamEntry t) (size : n = (streamLength s + 63) / 64)
    (pc : s.rip = atByte base (xorBodyOffset + 0x20)) :
    observations (chunksPath n s) s = observations (chunksPath n t) t := by
  induction n generalizing s t with
  | zero =>
    rw [chunksPath, chunksPath]
    exact guard_observations same a b
  | succ n ih =>
    have positive : 0 < streamLength s := by omega
    have positiveB : 0 < streamLength t := by rwa [← same.count]
    have body := iteration_public_trace (same.after_guard a b)
      (iteration_from_guard a positive) (iteration_from_guard b positiveB)
    have guards := guard_observations same a b
    by_cases short : streamLength s < 64
    · rw [chunk_events_tail n s short, chunk_events_tail n t (same.count ▸ short), body, guards]
    · have full : 64 ≤ streamLength s := Nat.le_of_not_lt short
      have fullB : 64 ≤ streamLength t := same.count ▸ full
      have as := copy_chunk s a positive
      have bs := copy_chunk t b positiveB
      have first := advance_chunk s a full
      have last := advance_chunk t b fullB
      have copyPC : (copiedChunk s).rip = (copiedChunk t).rip := by
        rw [as.pc, bs.pc, same.pc, same.count]
      have nextSize : n = (streamLength (advancedChunk s) + 63) / 64 := by rw [first.count]; omega
      have tail := ih _ _ (same.after_advance first last) (first.entry as a) (last.entry bs b)
        nextSize (first.pc.trans pc)
      rw [chunk_events_full n s a full pc, chunk_events_full n t b fullB (same.pc.symm.trans pc),
        body, guards, copyPC, tail]

structure SameXorInputs (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  key : s.regs.get .rdi = t.regs.get .rdi
  nonce : s.regs.get .rsi = t.regs.get .rsi
  input : s.regs.get .rcx = t.regs.get .rcx
  output : s.regs.get .r8 = t.regs.get .r8
  count : s.regs.get .r9 = t.regs.get .r9
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)


theorem stream_setup_pc (s : Cpu) (live : s.ms = none) :
    (streamSetup s).rip = s.rip + 32#64 := by
  change (execute inputSetup (enteredFrame .entry s)).rip = _
  rw [stream_setup_effect _ ((Crypto.HMACSHA256.X86_64.entered_frame_live _ _).trans live), entered_frame_pc]
  simp [Crypto.HMACSHA256.X86_64.HmacRoutine.allocLength, BitVec.add_assoc]

theorem SameXorInputs.entered {s t : Cpu} (same : SameXorInputs s t) (a : XorEntry s) (b : XorEntry t) :
    StreamCursor (streamSetup s) (streamSetup t) := by
  have setup (x : Cpu) (live : x.ms = none) :
      streamSetup x = {enteredFrame .entry x with
        regs := installedArgs (enteredFrame .entry x), rip := x.rip + 32#64} := by
    change execute inputSetup (enteredFrame .entry x) = _
    rw [stream_setup_effect _ ((Crypto.HMACSHA256.X86_64.entered_frame_live _ _).trans live), entered_frame_pc]
    simp [Crypto.HMACSHA256.X86_64.HmacRoutine.allocLength, BitVec.add_assoc]
  rw [setup s a.live, setup t b.live]
  constructor
  all_goals
    simp (config := {decide := true}) [installedArgs, StreamCursor, streamLength, streamKey,
      streamNonce, sourceBase, targetBase, Crypto.HMACSHA256.X86_64.entered_frame_stack,
      Crypto.HMACSHA256.X86_64.entered_frame_register, same.pc, same.stack, same.key, same.nonce,
      same.input, same.output, same.count]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5900000 in
theorem xor_public_trace {base : Val} {s t : Cpu} (same : SameXorInputs s t)
    (a : XorEntry s) (b : XorEntry t) (atEntry : s.rip = atByte base xorBodyOffset) :
    observations (xorPath s) s = observations (xorPath t) t := by
  let startA := streamSetup s
  let startB := streamSetup t
  let n := (streamLength startA + 63) / 64
  have cursor := same.entered a b
  have sizeB : (streamLength startB + 63) / 64 = n := by rw [← cursor.count]
  have startPC : startA.rip = atByte base (xorBodyOffset + 0x20) := by
    rw [stream_setup_pc s a.live, atEntry]
    exact atByte_add base xorBodyOffset 32
  have startPCB : startB.rip = atByte base (xorBodyOffset + 0x20) := cursor.pc.symm.trans startPC
  have pathA := (chunks_path n startA a.stream rfl startPC).executes
  have pathB := (chunks_path n startB b.stream sizeB.symm startPCB).executes
  have runA := stream_body n startA rfl a.stream
  have runB := stream_body n startB sizeB.symm b.stream
  have samePC : (runChunks n startA).rip = (runChunks n startB).rip := by
    rw [runA.pc, runB.pc, cursor.pc]
  have sameSP : (runChunks n startA).regs.get .rsp = (runChunks n startB).regs.get .rsp := by
    rw [runA.stack, runB.stack, cursor.stack]
  have functions := chunks_public_trace n startA startB cursor a.stream b.stream rfl startPC
  unfold xorPath
  change observations (xorEnter ++ chunksPath n startA ++ xorReturn) s =
    observations (xorEnter ++ chunksPath ((streamLength startB + 63) / 64) startB ++ xorReturn) t
  rw [sizeB]
  dsimp only [startA, startB] at pathA pathB runA runB samePC sameSP functions ⊢
  simp only [List.append_assoc, observations_append, prologue_effect s a.live, prologue_effect t b.live,
    pathA, pathB, functions, enter_events s a.live, enter_events t b.live,
    return_events _ (live_ms runA.live), return_events _ (live_ms runB.live), same.pc, same.stack, samePC, sameSP]

end Crypto.ChaCha20.X86_64
