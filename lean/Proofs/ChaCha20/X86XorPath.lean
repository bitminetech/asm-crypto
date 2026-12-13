import Proofs.ChaCha20.X86XorCopyPath
import Proofs.ChaCha20.X86StreamResult

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_live entered_frame_pc HmacRoutine)

private theorem live_ms {s : Cpu} (h : s.stopped = false) : s.ms = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
private theorem wrapper_fragments :
    linkedFragment xorBodyOffset xorEnter = true ∧
    linkedFragment (xorBodyOffset + 0x20) inputGuard = true ∧
    linkedFragment (xorBodyOffset + 0x25) (blockArguments ++ [localBlockCall]) = true ∧
    linkedFragment (xorBodyOffset + 0x3d) selectChunk = true ∧
    linkedFragment (xorBodyOffset + 0x46) [startIndex] = true ∧
    linkedFragment (xorBodyOffset + 0x5f) advanceStream = true ∧
    linkedFragment (xorBodyOffset + 0x6d) [startIndex] = true ∧
    linkedFragment (xorBodyOffset + 0x84) xorReturn = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def iterationPath (s : Cpu) : List Instr :=
  (blockArguments ++ [localBlockCall]) ++ blockPath ++ selectChunk ++ [startIndex] ++
    if streamLength s < 64 then copyPath .byte (streamLength s) else copyPath .word 8

attribute [local irreducible] execute runSlice runCopy runBlock enterBlock

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6600000 in
theorem iteration_path {base : Val} {s : Cpu} (entry : IterationEntry s)
    (pc : s.rip = atByte base (xorBodyOffset + 0x25)) :
    LinkedPath base s (iterationPath s) (runSlice s) := by
  let args := enterBlock s
  let padded := nestedBlock s
  let selected := execute selectChunk padded
  let start := startChunk s
  have call := call_effect s entry.block.live entry.block.target
  have readyBlock : args.ms = none := by
    change (enterBlock s).ms = none
    rw [call]
    exact live_ms entry.block.live
  have codeCall : execute (blockArguments ++ [localBlockCall]) s = args := by unfold args enterBlock; rfl
  have argumentPath := linked_fragment wrapper_fragments.2.2.1 pc
    (show (execute (blockArguments ++ [localBlockCall]) s).ms = none by rw [codeCall]; exact readyBlock)
  rw [codeCall] at argumentPath
  have target : args.rip = base := by
    change (enterBlock s).rip = base
    rw [call]
    change s.rip - 432#64 = base
    rw [pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have callee := (block_path args target (nested_admitted s entry.block).1).linked
  have returned : NestedResult s padded := nested_effect s entry.block
  have selectPC : padded.rip = atByte base (xorBodyOffset + 0x3d) := by
    rw [returned.returns, callReturn, pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have canonicalTail : canonical (padded.rip + 48#64) = true := by
    rw [returned.returns]
    simpa only [callReturn, BitVec.add_assoc] using entry.tail
  have selection : Selection padded selected := select_effect padded returned.live canonicalTail
  have direction := linked_fragment wrapper_fragments.2.2.2.1 selectPC (live_ms selection.live)
  have ⟨index, _, after, live, stays⟩ := index_effect selected selection.live
  change copyIndex start = 0#64 at index
  change start.rip = selected.rip + 2#64 at after
  change start.stopped = false at live
  have regCount := returned.keeps .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n : streamLength padded = streamLength s := congrArg BitVec.toNat regCount
  have lastPC : selected.rip = s.rip + (if streamLength s < 64 then 72#64 else 33#64) := by
    rw [selection.pc, n, returned.returns, callReturn]
    split <;> simp [BitVec.add_assoc, *]
  have keep (r : GPR) (rax : r ≠ .rax) (rcx : r ≠ .rcx) (rdi : r ≠ .rdi) (rsi : r ≠ .rsi)
      (rdx : r ≠ .rdx) (r12 : r ≠ .r12) (rsp : r ≠ .rsp) :
      start.regs.get r = s.regs.get r :=
    ((stays r rcx).trans (selection.regs r r12)).trans (returned.keeps r rax rdi rsi rdx rcx rsp)
  have sp : start.regs.get .rsp = s.regs.get .rsp :=
    ((stays _ (by decide)).trans (selection.regs _ (by decide))).trans returned.stack
  have source : X86_64.source start = sourceBase s := by
    change start.regs.get .r13 + copyIndex start = _
    rw [index, BitVec.add_zero]
    exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have targetDest : X86_64.target start = targetBase s := by
    change start.regs.get .r14 + copyIndex start = _
    rw [index, BitVec.add_zero]
    exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have scratch : X86_64.scratch start = s.regs.get .rsp := by
    change start.regs.get .rsp + copyIndex start = _
    rw [sp, index, BitVec.add_zero]
  have init : execute [startIndex] selected = start := by simp only [execute, List.foldl_cons, List.foldl_nil]; rfl
  have shaped := (argumentPath.append callee).append direction
  have startPC : start.rip = s.rip + (if streamLength s < 64 then 74#64 else 35#64) := by
    rw [after, lastPC]
    split <;> simp [BitVec.add_assoc, *]
  have permits (w : CopyWidth) (n : Nat) (cap : w.bytes * n = chunkLength s)
      (size : (w.limit start).toNat = chunkLength s) (address : canonical start.rip = true) :
      CopyEntry w n start := by
    refine ⟨live, address, ?_, ?_, ?_⟩
    · rw [size, index, cap]; exact (Nat.zero_add _).symm
    · rw [source, targetDest, cap]; exact entry.inputSeparate
    · rw [scratch, targetDest, cap]; exact entry.scratchSeparate
  rw [iterationPath, runSlice]
  by_cases small : streamLength s < 64
  · rw [if_pos small, if_pos small]
    have indexPC : selected.rip = atByte base (xorBodyOffset + 0x6d) := by
      rw [lastPC, if_pos small, pc]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
    have idx := linked_fragment wrapper_fragments.2.2.2.2.2.2.1 indexPC
      (show (execute [startIndex] selected).ms = none by rw [init]; exact live_ms live)
    rw [init] at idx
    have copyPC : start.rip = atByte base CopyWidth.byte.startOffset := by
      rw [after, indexPC]
      simp [atByte, xorBodyOffset, xorOffset, CopyWidth.startOffset, BitVec.add_assoc]
    have cap : chunkLength s = streamLength s := Nat.min_eq_right (by omega)
    have size : (CopyWidth.byte.limit start).toNat = chunkLength s := by
      change (start.regs.get .r15).toNat = _
      rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact cap.symm
    have safe := permits .byte (streamLength s) (by rw [cap]; exact Nat.one_mul _) size
      (by rw [startPC, if_pos small]; exact entry.byteLoop)
    exact (shaped.append idx).append (copy_path .byte (streamLength s) start copyPC safe)
  · rw [if_neg small, if_neg small]
    have indexPC : selected.rip = atByte base (xorBodyOffset + 0x46) := by
      rw [lastPC, if_neg small, pc]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
    have idx := linked_fragment wrapper_fragments.2.2.2.2.1 indexPC
      (show (execute [startIndex] selected).ms = none by rw [init]; exact live_ms live)
    rw [init] at idx
    have copyPC : start.rip = atByte base CopyWidth.word.startOffset := by
      rw [after, indexPC]
      simp [atByte, xorBodyOffset, xorOffset, CopyWidth.startOffset, BitVec.add_assoc]
    have cap : chunkLength s = 64 := Nat.min_eq_left (by omega)
    have safe := permits .word 8 (by rw [cap]; rfl) (by rw [cap]; rfl)
      (by rw [startPC, if_neg small]; exact entry.wordLoop)
    exact (shaped.append idx).append (copy_path .word 8 start copyPC safe)

def chunksPath : Nat → Cpu → List Instr
  | 0, _ => inputGuard
  | n + 1, s =>
    let ready := execute inputGuard s
    inputGuard ++ iterationPath ready ++
      if streamLength s < 64 then [] else advanceStream ++ chunksPath n (advancedChunk s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
theorem chunks_path {base : Val} (n : Nat) (s : Cpu) (entry : StreamEntry s)
    (count : n = (streamLength s + 63) / 64) (pc : s.rip = atByte base (xorBodyOffset + 0x20)) :
    LinkedPath base s (chunksPath n s) (runChunks n s) := by
  have guardPart (p : Cpu) (h : StreamEntry p) (atPC : p.rip = atByte base (xorBodyOffset + 0x20)) :
      LinkedPath base p inputGuard (execute inputGuard p) :=
    linked_fragment wrapper_fragments.2.1 atPC (live_ms (guard_effect p h.live h.code.exit).2.2.2)
  induction n generalizing s with
  | zero => rw [chunksPath, runChunks]; exact guardPart s entry pc
  | succ n ih =>
    have guard := guard_effect s entry.live entry.code.exit
    have first := guardPart s entry pc
    have npos : 0 < streamLength s := by omega
    let ready := execute inputGuard s
    let body := copiedChunk s
    let next := advancedChunk s
    have atBody : ready.rip = atByte base (xorBodyOffset + 0x25) := by
      rw [guard.1, if_neg (by omega), pc]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
    have acc := iteration_from_guard entry npos
    have middle := iteration_path acc atBody
    rw [chunksPath, runChunks]
    by_cases short : streamLength s < 64
    · rw [if_pos short, if_pos short, List.append_nil]
      exact first.append middle
    · rw [if_neg short, if_neg short]
      have outcome : ChunkResult s body := copy_chunk s entry npos
      have after : body.rip = atByte base (xorBodyOffset + 0x5f) := by
        rw [outcome.pc, if_neg short, pc]
        simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
      have step := advance_chunk s entry (by omega)
      have jump := linked_fragment wrapper_fragments.2.2.2.2.2.1 after (live_ms step.live)
      have remaining : n = (streamLength next + 63) / 64 := by rw [step.count]; omega
      have resume : next.rip = atByte base (xorBodyOffset + 0x20) := step.pc.trans pc
      exact (first.append middle).append (jump.append (ih next (step.entry outcome entry) remaining resume))

def xorPath (s : Cpu) : List Instr :=
  let start := streamSetup s
  xorEnter ++ chunksPath ((streamLength start + 63) / 64) start ++ xorReturn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6300000 in
theorem xor_path {base : Val} (s : Cpu) (entry : XorEntry s) (pc : s.rip = atByte base xorBodyOffset) :
    LinkedPath base s (xorPath s) (runXor s) := by
  let ready := streamSetup s
  let n := (streamLength ready + 63) / 64
  let done := runChunks n ready
  have enter : execute xorEnter s = ready := prologue_effect s entry.live
  have first := linked_fragment wrapper_fragments.1 pc
    (show (execute xorEnter s).ms = none by rw [enter]; exact live_ms entry.stream.live)
  rw [enter] at first
  have start : ready.rip = atByte base (xorBodyOffset + 0x20) := by
    change (execute inputSetup (enteredFrame .entry s)).rip = _
    rw [stream_setup_effect _ ((entered_frame_live _ _).trans entry.live)]
    change (enteredFrame .entry s).rip + 18#64 = _
    rw [entered_frame_pc, pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc, HmacRoutine.allocLength]
  have body := chunks_path n ready entry.stream rfl start
  have work := stream_body n ready rfl entry.stream
  have finish : done.rip = atByte base (xorBodyOffset + 0x84) := by
    rw [work.pc, start]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have final := (xor_serial s entry).live
  have path : runXor s = execute xorReturn done := by rw [runXor, enter]
  rw [path] at final ⊢
  have closing := linked_fragment wrapper_fragments.2.2.2.2.2.2.2 finish final
  exact (first.append body).append closing

end Crypto.ChaCha20.X86_64
