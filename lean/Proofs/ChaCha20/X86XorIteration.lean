import Proofs.ChaCha20.X86XorProgress

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (read8_of_cell)

def sourceBase (s : Cpu) : Val := s.regs.get .r13
def targetBase (s : Cpu) : Val := s.regs.get .r14
def startChunk (s : Cpu) : Cpu := step startIndex (execute selectChunk (nestedBlock s))
def chunkLength (s : Cpu) : Nat := min 64 (streamLength s)

def runSlice (s : Cpu) : Cpu :=
  let start := startChunk s
  if streamLength s < 64 then runCopy .byte (streamLength s) start else runCopy .word 8 start

structure IterationEntry (s : Cpu) : Prop where
  block : NestedEntry s
  tail : canonical (s.rip + 65#64) = true
  wordLoop : canonical (s.rip + 28#64) = true
  byteLoop : canonical (s.rip + 67#64) = true
  inputSeparate : ∀ i < chunkLength s, ∀ j < chunkLength s,
    atByte (sourceBase s) i ≠ atByte (targetBase s) j
  scratchSeparate : ∀ i < chunkLength s, ∀ j < chunkLength s,
    atByte (s.regs.get .rsp) i ≠ atByte (targetBase s) j
  inputStable : ∀ i < chunkLength s,
    64 ≤ (atByte (sourceBase s) i - s.regs.get .rsp).toNat ∧
    8 ≤ (atByte (sourceBase s) i - callStack s).toNat
  nonempty : 0 < streamLength s

structure IterationResult (s out : Cpu) : Prop where
  output : ∀ i, ∀ h : i < chunkLength s,
    (byteView out.mem).read8 (atByte (targetBase s) i) =
      (byteView s.mem).read8 (atByte (sourceBase s) i) ^^^
        ((Crypto.Reference.chacha20Block (readBytes (byteView s.mem) (streamKey s) 32) (streamCounter s)
          (readBytes (byteView s.mem) (streamNonce s) 12))[i]'(h.trans_le (Nat.min_le_left _ _))).toBitVec
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .r12 →
    out.regs.get r = s.regs.get r
  stack : out.regs.get .rsp = s.regs.get .rsp
  counter : streamCounter out = streamCounter s + 1
  live : out.stopped = false
  pc : out.rip = s.rip + (if streamLength s < 64 then 88#64 else 51#64)
  exterior : ∀ a, 64 ≤ (a - s.regs.get .rsp).toNat → 8 ≤ (a - callStack s).toNat →
    chunkLength s ≤ (a - targetBase s).toNat → (byteView out.mem).cells a = (byteView s.mem).cells a

private theorem chunkByte {mem : Arm64.Memory} {base : Val} {bytes : Vector UInt8 64}
    (h : readBytes mem base 64 = bytes) (i : Nat) (hi : i < 64) :
    mem.read8 (atByte base i) = (bytes[i]).toBitVec := by
  have one := congrArg (fun seq : Vector UInt8 64 => (seq[i]'hi).toBitVec) h
  simpa only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, atByte] using one

attribute [local irreducible] nestedBlock execute runCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4300000 in
theorem iteration_effect (s : Cpu) (entry : IterationEntry s) :
    IterationResult s (runSlice s) := by
  let block := nestedBlock s
  let selected := execute selectChunk block
  let start := step startIndex selected
  have call : NestedResult s block := nested_effect s entry.block
  have fall : canonical (block.rip + 48#64) = true := by
    rw [call.returns]
    simpa only [callReturn, BitVec.add_assoc] using entry.tail
  have select : Selection block selected := select_effect block call.live fall
  have countBlock : streamLength block = streamLength s :=
    congrArg BitVec.toNat (call.keeps .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have counterBlock : streamCounter block = streamCounter s :=
    congrArg (fun v : Val => UInt32.ofBitVec (v.setWidth 32))
      (call.keeps .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have ⟨index, memory, rip, live, preserved⟩ := index_effect selected select.live
  have keep (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdi) (e : r ≠ .rsi)
      (f : r ≠ .rdx) (g : r ≠ .r12) (h : r ≠ .rsp) : start.regs.get r = s.regs.get r :=
    ((preserved r c).trans (select.regs r g)).trans (call.keeps r a d e f c h)
  have stack : start.regs.get .rsp = s.regs.get .rsp :=
    ((preserved _ (by decide)).trans (select.regs _ (by decide))).trans call.stack
  have keepEither (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdi) (e : r ≠ .rsi)
      (f : r ≠ .rdx) (g : r ≠ .r12) : start.regs.get r = s.regs.get r := by
    by_cases sp : r = .rsp
    · subst r; exact stack
    · exact keep r a c d e f g sp
  have atStart : start.rip = s.rip + (if streamLength s < 64 then 67#64 else 28#64) := by
    change start.rip = _ at rip
    rw [rip, select.pc, countBlock, call.returns, callReturn]
    split <;> simp [BitVec.add_assoc, *]
  have source : X86_64.source start = sourceBase s := by
    change start.regs.get .r13 + copyIndex start = _
    rw [index, BitVec.add_zero]
    exact keepEither _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have target : X86_64.target start = targetBase s := by
    change start.regs.get .r14 + copyIndex start = _
    rw [index, BitVec.add_zero]
    exact keepEither _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have scratch : X86_64.scratch start = s.regs.get .rsp := by
    change start.regs.get .rsp + copyIndex start = _
    rw [stack, index, BitVec.add_zero]
  have startMem : start.mem = block.mem := memory.trans select.mem
  have counter : streamCounter start = streamCounter s + 1 := by
    have keepCounter : streamCounter start = streamCounter selected :=
      congrArg (fun v : Val => UInt32.ofBitVec (v.setWidth 32)) (preserved .r12 (by decide))
    rw [keepCounter, select.counter, counterBlock]
  have finish (w : CopyWidth) (n : Nat) (positive : n ≠ 0) (limit : (w.limit start).toNat = chunkLength s)
      (count : w.bytes * n = chunkLength s) (fetch : canonical start.rip = true)
      (pc : start.rip + (13#64 + w.after) = s.rip + (if streamLength s < 64 then 88#64 else 51#64)) :
      IterationResult s (runCopy w n start) := by
    have c : CopyEntry w n start := by
      refine ⟨live, fetch, ?_, ?_, ?_⟩
      · rw [limit, index, count]; simp
      · rw [source, target, count]; exact entry.inputSeparate
      · rw [scratch, target, count]; exact entry.scratchSeparate
    have report := copy_loop w n start c
    have writes := report.writes
    rw [source, target, scratch, count, startMem] at writes
    have outCounter : streamCounter (runCopy w n start) = streamCounter start :=
      congrArg (fun v : Val => UInt32.ofBitVec (v.setWidth 32)) (report.keeps .r12 (by decide) (by decide))
    refine ⟨?_, ?_, (report.keeps .rsp (by decide) (by decide)).trans stack, outCounter.trans counter,
      report.live, ?_, ?_⟩
    · intro i hi
      have stable := entry.inputStable i hi
      rw [writes.1 i hi, chunkByte call.bytes i (hi.trans_le (Nat.min_le_left _ _))]
      rw [read8_of_cell _ (call.exterior _ stable.1 stable.2)]
    · intro r a c d e f g
      exact (report.keeps r c a).trans (keepEither r a c d e f g)
    · rw [report.pc, if_neg positive]
      exact pc
    · intro a scratch stack target
      exact (writes.2 a target).trans (call.exterior a scratch stack)
  change IterationResult s (if streamLength s < 64 then runCopy .byte (streamLength s) start else runCopy .word 8 start)
  by_cases small : streamLength s < 64
  · have width : chunkLength s = streamLength s := Nat.min_eq_right (by omega)
    have limit : (CopyWidth.byte.limit start).toNat = chunkLength s := by
      rw [width]
      exact congrArg BitVec.toNat (keepEither .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    rw [if_pos small]
    exact finish .byte _ (by have := entry.nonempty; omega) limit
      (by simp [CopyWidth.bytes, width]) (by rw [atStart, if_pos small]; exact entry.byteLoop)
      (by simp [atStart, small, CopyWidth.after, BitVec.add_assoc])
  · have width : chunkLength s = 64 := Nat.min_eq_left (by omega)
    rw [if_neg small]
    exact finish .word 8 (by decide) (by rw [width]; rfl) (by rw [width]; rfl)
      (by rw [atStart, if_neg small]; exact entry.wordLoop)
      (by simp [atStart, small, CopyWidth.after, BitVec.add_assoc])

end Crypto.ChaCha20.X86_64
