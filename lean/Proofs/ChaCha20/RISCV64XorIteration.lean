import Proofs.ChaCha20.RISCV64XorCall

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)

def chunkLength (s : CPU) : Nat := min 64 (remainingBytes s)

def runIteration (s : CPU) : CPU := runChunkCopy (chunkLength s) (prepareCopy (nestedBlock s))

structure IterationEntry (s : CPU) : Prop where
  block : NestedEntry s
  sourceSeparate : ∀ i < chunkLength s, ∀ j < chunkLength s, atByte (source s) i ≠ atByte (target s) j
  streamSeparate : ∀ i < chunkLength s, ∀ j < chunkLength s, atByte (s.reg 2#5) i ≠ atByte (target s) j
  sourceStable : ∀ i < chunkLength s,
    96 ≤ (atByte (source s) i - frameBase s).toNat ∧ 64 ≤ (atByte (source s) i - s.reg 2#5).toNat ∧
    4 ≤ (atByte (source s) i - counterAddress s).toNat

structure IterationResult (s out : CPU) : Prop where
  output : ∀ i, ∀ h : i < chunkLength s,
    out.mem.read8 (atByte (target s) i) = s.mem.read8 (atByte (source s) i) ^^^
      ((Crypto.Reference.chacha20Block (readBytes s.mem (streamKey s) 32) (streamCounter s)
        (readBytes s.mem (streamNonce s) 12))[i]'(h.trans_le (Nat.min_le_left _ _))).toBitVec
  nextSource : source out = atByte (source s) (chunkLength s)
  nextTarget : target out = atByte (target s) (chunkLength s)
  remaining : remainingBytes out = remainingBytes s - chunkLength s
  key : streamKey out = streamKey s
  nonce : streamNonce out = streamNonce s
  counter : streamCounter out = streamCounter s + 1
  stack : out.reg 2#5 = s.reg 2#5
  pc : out.pc = s.pc - 4#64
  exterior : ∀ a, 96 ≤ (a - frameBase s).toNat → 64 ≤ (a - s.reg 2#5).toNat →
    4 ≤ (a - counterAddress s).toNat → chunkLength s ≤ (a - target s).toNat → out.mem.cells a = s.mem.cells a

private theorem chunkByte {mem : Arm64.Memory} {base : Addr} {bytes : Vector UInt8 64}
    (h : readBytes mem base 64 = bytes) (i : Nat) (hi : i < 64) :
    mem.read8 (atByte base i) = (bytes[i]).toBitVec := by
  have one := congrArg (fun seq : Vector UInt8 64 => (seq[i]'hi).toBitVec) h
  simpa only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, atByte] using one

set_option maxHeartbeats 4000000 in
theorem iteration_effect (s : CPU) (entry : IterationEntry s) :
    IterationResult s (runIteration s) := by
  let afterBlock := nestedBlock s
  let start := prepareCopy afterBlock
  let out := runChunkCopy (chunkLength s) start
  have block : NestedResult s afterBlock := nested_effect s entry.block
  have selection : CopySelection afterBlock start := choice_effect afterBlock
  have keep (r : Reg) (saved : ∃ i : Fin 12, stackWord i.val = r) : afterBlock.reg r = s.reg r := by
    obtain ⟨i, rfl⟩ := saved
    exact block.saves i.val i.isLt
  have src : source start = source s := selection.source.trans (keep 20#5 ⟨4, rfl⟩)
  have dst : target start = target s := selection.target.trans (keep 21#5 ⟨5, rfl⟩)
  have ks : scratch start = s.reg 2#5 := selection.stream.trans block.stack
  have beforeSize : remainingBytes afterBlock = remainingBytes s :=
    congrArg BitVec.toNat (keep 22#5 ⟨6, rfl⟩)
  have copyEntry : ChunkCopyEntry (chunkLength s) start := by
    refine ⟨selection.chunk.trans (congrArg (min 64) beforeSize), Nat.min_le_left _ _, ?_, ?_⟩
    · rw [src, dst]
      exact entry.sourceSeparate
    · rw [ks, dst]
      exact entry.streamSeparate
  obtain ⟨writes, sourceNext, targetNext, atGuard, unchanged⟩ := chunk_copy _ start copyEntry
  change XorWrites (source start) (scratch start) (target start) (chunkLength s) start.mem out.mem at writes
  rw [src, dst, ks, selection.mem] at writes
  have keepSelected (r : Reg) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5)
      (h20 : r ≠ 20#5) (h21 : r ≠ 21#5) (h28 : r ≠ 28#5) (h29 : r ≠ 29#5) :
      out.reg r = start.reg r := unchanged r h5 h6 h7 h20 h21 h28 h29
  change IterationResult s out
  refine ⟨?_, sourceNext.trans (congrArg (fun p => atByte p (chunkLength s)) src),
    targetNext.trans (congrArg (fun p => atByte p (chunkLength s)) dst), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have ⟨apartFrame, apartScratch, apartCounter⟩ := entry.sourceStable i hi
    have sourceCell := block.exterior _ apartFrame apartScratch apartCounter
    rw [writes.1 i hi, chunkByte block.output i (hi.trans_le (Nat.min_le_left _ _))]
    simp only [Arm64.Memory.read8, sourceCell]
  · unfold remainingBytes
    rw [keepSelected _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    change remainingBytes start = _
    rw [selection.rest, beforeSize]
    rfl
  · change out.reg 9#5 = _
    rw [keepSelected _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      selection.keeps _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep 9#5 ⟨1, rfl⟩
  · change out.reg 18#5 = _
    rw [keepSelected _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      selection.keeps _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep 18#5 ⟨2, rfl⟩
  · change UInt32.ofBitVec ((out.reg 19#5).setWidth 32) = _
    rw [keepSelected _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    change streamCounter start = _
    rw [selection.counter]
    exact congrArg (fun c : Addr => UInt32.ofBitVec (c.setWidth 32) + 1) (keep 19#5 ⟨3, rfl⟩)
  · rw [keepSelected _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      selection.keeps _ (by decide) (by decide) (by decide) (by decide) (by decide), block.stack]
  · change out.pc = _ at atGuard
    rw [atGuard, selection.pc, block.pc]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro p callee scratch counter output
    exact (writes.2 p output).trans (block.exterior p callee scratch counter)

end Crypto.ChaCha20.RISCV64
