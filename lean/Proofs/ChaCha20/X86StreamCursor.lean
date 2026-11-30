import Proofs.ChaCha20.X86StreamResult

namespace Crypto.ChaCha20.X86_64

open X86

structure StreamCursor (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  key : streamKey s = streamKey t
  nonce : streamNonce s = streamNonce t
  source : sourceBase s = sourceBase t
  target : targetBase s = targetBase t
  count : streamLength s = streamLength t

structure CopyPreparation (s : Cpu) : Prop where
  live : (startChunk s).stopped = false
  index : copyIndex (startChunk s) = 0#64
  stack : (startChunk s).regs.get .rsp = s.regs.get .rsp
  input : (startChunk s).regs.get .r13 = sourceBase s
  output : (startChunk s).regs.get .r14 = targetBase s
  count : (startChunk s).regs.get .r15 = s.regs.get .r15
  pc : (startChunk s).rip = s.rip + (if streamLength s < 64 then 67#64 else 28#64)

attribute [local irreducible] execute nestedBlock startChunk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem prepare_copy (s : Cpu) (entry : IterationEntry s) : CopyPreparation s := by
  let mid := nestedBlock s
  let ready := execute selectChunk mid
  have call := nested_effect s entry.block
  have tail : canonical (mid.rip + 48#64) = true := by
    change canonical ((nestedBlock s).rip + 48#64) = true
    rw [call.returns]
    simpa only [callReturn, BitVec.add_assoc] using entry.tail
  have selection : Selection mid ready := select_effect mid call.live tail
  have ⟨index, _, pos, live, regs⟩ := index_effect ready selection.live
  rw [← show startChunk s = step startIndex ready by unfold startChunk; rfl] at index pos live regs
  have kept (r : GPR) (a : r ≠ .rax) (b : r ≠ .rdi) (c : r ≠ .rsi) (d : r ≠ .rdx)
      (e : r ≠ .rcx) (f : r ≠ .r12) (g : r ≠ .rsp) :
      (startChunk s).regs.get r = s.regs.get r :=
    ((regs r e).trans (selection.regs r f)).trans (call.keeps r a b c d e g)
  have count := call.keeps .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨live, index, ((regs _ (by decide)).trans (selection.regs _ (by decide))).trans call.stack,
    kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [pos, selection.pc, show streamLength mid = streamLength s from congrArg BitVec.toNat count, call.returns]
  unfold callReturn
  split <;> simp [BitVec.add_assoc, *]

theorem CopyPreparation.addresses {s : Cpu} (ready : CopyPreparation s) :
    source (startChunk s) = sourceBase s ∧ target (startChunk s) = targetBase s ∧
      scratch (startChunk s) = s.regs.get .rsp := by
  have index : (startChunk s).regs.get .rcx = 0#64 := ready.index
  simp only [source, target, scratch, index, BitVec.add_zero, ready.input, ready.output, ready.stack, and_self]

theorem CopyPreparation.entry {s : Cpu} (prep : CopyPreparation s) (entry : IterationEntry s)
    (w : CopyWidth) (n : Nat) (cap : w.bytes * n = chunkLength s)
    (limit : (w.limit (startChunk s)).toNat = chunkLength s)
    (canonicalPC : canonical (startChunk s).rip = true) : CopyEntry w n (startChunk s) := by
  obtain ⟨src, dst, ks⟩ := prep.addresses
  refine ⟨prep.live, canonicalPC, ?_, ?_, ?_⟩
  · rw [limit, prep.index, cap]; exact (Nat.zero_add _).symm
  · rw [src, dst, cap]; exact entry.inputSeparate
  · rw [ks, dst, cap]; exact entry.scratchSeparate

theorem CopyPreparation.tail_entry {s : Cpu} (prep : CopyPreparation s) (entry : IterationEntry s)
    (short : streamLength s < 64) : CopyEntry .byte (streamLength s) (startChunk s) := by
  have size : chunkLength s = streamLength s := Nat.min_eq_right (by omega)
  apply prep.entry entry
  · rw [size]; exact Nat.one_mul _
  · change ((startChunk s).regs.get .r15).toNat = _
    rw [prep.count, size]; rfl
  · rw [prep.pc, if_pos short]; exact entry.byteLoop

theorem CopyPreparation.word_entry {s : Cpu} (prep : CopyPreparation s) (entry : IterationEntry s)
    (full : 64 ≤ streamLength s) : CopyEntry .word 8 (startChunk s) := by
  have size : chunkLength s = 64 := Nat.min_eq_left full
  apply prep.entry entry
  · rw [size]; rfl
  · rw [size]; rfl
  · rw [prep.pc, if_neg (Nat.not_lt.mpr full)]; exact entry.wordLoop

theorem StreamCursor.after_guard {s t : Cpu} (same : StreamCursor s t) (es : StreamEntry s) (et : StreamEntry t) :
    StreamCursor (execute inputGuard s) (execute inputGuard t) := by
  obtain ⟨pcA, _, regsA, _⟩ := guard_effect s es.live es.code.exit
  obtain ⟨pcB, _, regsB, _⟩ := guard_effect t et.live et.code.exit
  refine ⟨by rw [pcA, pcB, same.pc, same.count], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [sourceBase, targetBase, streamKey, streamNonce, streamLength, regsA, regsB]
  all_goals first | exact same.stack | exact same.key | exact same.nonce | exact same.source |
    exact same.target | exact same.count

theorem StreamCursor.after_advance {s t : Cpu} (same : StreamCursor s t)
    (a : FullChunk s (advancedChunk s)) (b : FullChunk t (advancedChunk t)) :
    StreamCursor (advancedChunk s) (advancedChunk t) := by
  constructor
  · rw [a.pc, b.pc, same.pc]
  · rw [a.stack, b.stack, same.stack]
  · rw [a.key, b.key, same.key]
  · rw [a.nonce, b.nonce, same.nonce]
  · rw [a.src, b.src, same.source]
  · rw [a.dst, b.dst, same.target]
  · rw [a.count, b.count, same.count]

end Crypto.ChaCha20.X86_64
