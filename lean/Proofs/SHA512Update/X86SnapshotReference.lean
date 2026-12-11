import Proofs.SHA512Update.X86FreshDirect

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Update (segmentBytes readBlocks_segmentBytes)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.SHA512Blocks.X86_64 (addresses snapshot argumentBlocks CompressorResult)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Update.ARM64 (readInput read_chain_word)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ChaCha20 (readBytes)

theorem CallerMemory.snapshot_payload {base rights entry message extent offset} {core : Cpu} {n : Val}
    (caller : CallerMemory base rights entry message extent)
    (source : core.regs.get .rsi = entry.regs.get .rsi + BitVec.ofNat 64 (message.offset + offset))
    (bound : offset + 128 * n.toNat ≤ message.bytes.size)
    (preserved : ∀ p, (descriptorRegion entry extent).Contains p → core.mem.read p = entry.mem.read p) :
    (snapshot core n).data = segmentBytes message.bytes.data offset (128 * n.toNat) := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  let j := offset + i
  have jlt : j < message.bytes.size := by change i < 128 * n.toNat at hi; omega
  have original := caller.encoded.bytes ⟨j, jlt⟩
  rw [byteView_read] at original
  change entry.mem.read (entry.regs.get .rsi + BitVec.ofNat 64 (message.offset + j)) = message.bytes[j]!.toBitVec at original
  have inside := caller.descriptor_byte j jlt
  have limit : i < 128 * n.toNat := hi
  have lhs : (snapshot core n).data[i].toBitVec = message.bytes[j].toBitVec := by
    change (readBytes (byteView core.mem) (core.regs.get .rsi) (128 * n.toNat))[i].toBitVec = _
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, preserved _ inside, original,
      getElem!_pos message.bytes _ jlt]
  have rhs : ((segmentBytes message.bytes.data offset (128 * n.toNat))[i]'limit) = message.bytes[j] := by
    simp only [segmentBytes, Vector.getElem_ofFn]
    change message.bytes.data[j]! = _
    rw [getElem!_pos message.bytes.data _ jlt]
    rfl
  exact lhs.trans (congrArg UInt8.toBitVec rhs).symm

theorem inputHash_of_context {core : Cpu} {mem : Mem} {ctx : Val}
    (loc : core.regs.get .rdi = ctx)
    (preserved : ∀ j < 64, core.mem.read (ctx + BitVec.ofNat 64 j) = mem.read (ctx + BitVec.ofNat 64 j)) :
    inputHash core = (readInput (byteView mem) ctx).chain := by
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i hi
  let w : Fin 8 := ⟨i, hi⟩
  change (inputHash core).words.get w = (readInput (byteView mem) ctx).chain.words.get w
  have read : (inputHash core).words.get w = core.mem.readSize .q (hashAddress core + BitVec.ofNat 64 (8 * w.val)) := by
    clear_value w
    fin_cases w <;> rfl
  rw [read, read_chain_word, ← byteView_read64, show hashAddress core = ctx from loc]
  apply read_qword
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply preserved
  have := w.isLt
  have := j.isLt
  omega

theorem compression_chain {core out : Cpu} {n : Val} {ctx : Val}
    (result : CompressorResult core out (argumentBlocks (snapshot core n)))
    (loc : core.regs.get .rdi = ctx) :
    (readInput (byteView out.mem) ctx).chain =
      compressBlocks (inputHash core) (argumentBlocks (snapshot core n)) := by
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i hi
  let w : Fin 8 := ⟨i, hi⟩
  change (readInput (byteView out.mem) ctx).chain.words.get w = _
  rw [read_chain_word, ← byteView_read64, ← show hashAddress core = ctx from loc, result.digest]
  rfl

end Crypto.SHA512Update.X86_64
