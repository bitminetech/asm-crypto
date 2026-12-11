import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86UnalignedEnd
import Proofs.SHA512Update.PayloadBlocks

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (tailCopied tailReturned)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Reference.SHA512Update (pending chain ethLibChain seeded_chain_agrees seeded_chain_from_segments
  segmentBytes updateByteList payload_blocks_by_copy)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

set_option maxRecDepth 8192 in
theorem CallerMemory.unaligned_refill_chain {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (g : SlowRefillRounds base rights s message)
    (fx : SlowRoundsEffect (slowRefillStart s) (slowRefillStop s) (refillDirectCount s).toNat) :
    (readInput (byteView (slowExit (slowRefillStop s)).mem) (s.regs.get .rdi)).chain =
      chain (readInput (byteView s.mem) (s.regs.get .rdi)) message.bytes.data := by
  let r := slowRefillStart s
  let stop := slowRefillStop s
  let q := (refillDirectCount s).toNat
  let k := refillCount s
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  have begin := g.site 0 (Nat.zero_le _)
  change SlowRegionSite base s r message (k + 128 * 0) at begin
  simp only [Nat.mul_zero, Nat.add_zero] at begin
  have last := g.site q (Nat.le_refl _)
  change SlowRegionSite base s stop message (k + 128 * q) at last
  have small : (stop.regs.get .r12).toNat < 128 := by
    have length := g.length q (Nat.le_refl _)
    change (stop.regs.get .r12).toNat = _ at length
    rw [length, show q = _ from refillDirectCount_nat s]
    omega
  have jump := (caller.slow_gate_admission last.pc last.live last.text).1
  obtain ⟨_, _, mem, _⟩ := slow_gate_tail (root := base - 176#64) last.live
    (by rw [BitVec.sub_add_cancel]; exact last.pc) small jump
  have output : (readInput (byteView (slowExit stop).mem) ctx).chain = contextChain stop := by
    change (readInput (byteView (run slowGate stop).mem) ctx).chain = _
    rw [mem, contextChain, last.context]
    rfl
  have seed : contextChain r = compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1) := by
    rw [contextChain, begin.context]
    exact caller.first_refill_chain active enough
  have total : k + 128 * q + refillResidual s = message.bytes.size :=
    (refillLength_partition s).trans caller.payload_count
  have kept (p : Val) (seen : (descriptorRegion s extent).Contains p) : r.mem.read p = s.mem.read p := by
    obtain ⟨df, _, _⟩ := caller.refill_context_geometry
    have noCtx : ¬ (contextRegion s).Contains p := fun h => caller.contextDescriptor p ⟨h, seen⟩
    have noFrame : ¬ (frameRegion s).Contains p := fun h => caller.frameDescriptor p ⟨h, seen⟩
    exact (g.advance.preserves p (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid df p h))
      (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid (by change 720 ≤ 768; decide) p h))
      (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid (by change 64 ≤ 200; decide) p h))).trans
      (described_bytes caller.opening p (caller.save_away p noFrame) (caller.count_away p noCtx))
  have copies (i : Nat) (hi : i ∈ List.range q) :
      readBytes (byteView r.mem) (r.regs.get .rbp + BitVec.ofNat 64 (128 * i)) 128 =
        segmentBytes message.bytes.data (k + 128 * i) 128 := by
    have ilt := List.mem_range.mp hi
    apply Vector.ext
    intro j hj
    apply UInt8.toBitVec_inj.mp
    have jl : k + 128 * i + j < message.bytes.size := by omega
    have addr : r.regs.get .rbp + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j =
        s.regs.get .rsi + BitVec.ofNat 64 (message.offset + (k + 128 * i + j)) := by
      rw [begin.source, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    simp only [readBytes, segmentBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read, addr]
    rw [kept _ (caller.descriptor_byte _ jl)]
    have original := caller.encoded.bytes ⟨k + 128 * i + j, jl⟩
    rw [byteView_read] at original
    change _ = message.bytes[k + 128 * i + j]!.toBitVec at original
    rw [getElem!_pos message.bytes (k + 128 * i + j) jl] at original
    rw [getElem!_pos message.bytes.data (k + 128 * i + j) jl]
    exact original
  have blocks : slowBlocks r q = readBlocks (segmentBytes message.bytes.data k (128 * q)).toArray q := by
    rw [← payload_blocks_by_copy, slowBlocks]
    apply List.flatMap_congr
    intro i hi
    rw [copies i hi]
  have qNat : q = (message.bytes.size - k) / 128 := by
    rw [show q = _ from refillDirectCount_nat s, refillRemaining_nat, caller.payload_count]
  obtain ⟨size, firstCount⟩ := caller.reference_refill_counts active enough
  have spec := seeded_chain_from_segments input message.bytes.data
  rw [seeded_chain_agrees, size, firstCount, show message.bytes.data.size = message.bytes.size from rfl] at spec
  calc
    _ = contextChain stop := output
    _ = compressBlocks (contextChain r) (slowBlocks r q) := fx.chain
    _ = chain input message.bytes.data := by rw [seed, blocks, qNat, spec]

theorem CallerMemory.unaligned_refill_update {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (unaligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 ≠ 0#64)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    let stage := slowExit (slowRefillStop s)
    let out := tailReturned stage (refillResidual s)
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s (tailCopied stage (refillResidual s)) out ∧
      StateMatches (byteView out.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView out.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p) := by
  let g := caller.unaligned_rounds active enough unaligned
  obtain ⟨endPhase, fx, _⟩ := caller.unaligned_refill_end g
  exact caller.full_refill_output active enough fit endPhase (caller.unaligned_refill_chain active enough g fx)

end Crypto.SHA512Update.X86_64
