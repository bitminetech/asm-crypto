import Proofs.SHA512Update.X86AlignedRefillTail
import Proofs.SHA512Update.X86SnapshotReference

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Update (pending segmentBytes readBlocks_segmentBytes refillSize refillBlockCount)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (snapshot argumentBlocks)
open Crypto.SHA512Update.ARM64 (readInput)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

theorem input_count (s : Cpu) :
    (readInput (byteView s.mem) (s.regs.get .rdi)).count = updateCountWord s := (byteView_read64 _ _).symm

theorem input_tail_size (s : Cpu) :
    (readInput (byteView s.mem) (s.regs.get .rdi)).tail.toArray.size = fillCount s := by
  rw [Vector.size_toArray, input_count, fillCount_mod]

theorem fillCount_pos {s : Cpu} (active : updateCountWord s &&& 127#64 ≠ 0#64) : 0 < fillCount s := by
  by_contra! h
  exact active (BitVec.eq_of_toNat_eq (by change fillCount s = 0; omega))

theorem full_refill_count {s : Cpu} (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat) :
    fillCount s + refillCount s = 128 := by
  have small : fillCount s < 128 := by rw [fillCount_mod]; exact Nat.mod_lt _ (by decide)
  have k : refillCount s = 128 - fillCount s := Nat.min_eq_right (by omega)
  omega

theorem CallerMemory.reference_refill_counts {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat) :
    let input := readInput (byteView s.mem) (s.regs.get .rdi)
    refillSize input message.bytes.data = refillCount s ∧ refillBlockCount input message.bytes.data = 1 := by
  let input := readInput (byteView s.mem) (s.regs.get .rdi)
  have pos := fillCount_pos active
  have k := full_refill_count enough
  have size : refillSize input message.bytes.data = refillCount s := by
    rw [refillSize, show input.tail.toArray.size = fillCount s from input_tail_size s, if_neg (by omega),
      refillCount, caller.payload_count, Nat.min_comm]
    rfl
  exact ⟨size, by rw [refillBlockCount, size, show input.tail.toArray.size = fillCount s from input_tail_size s,
    if_pos ⟨by omega, k⟩]⟩

theorem CallerMemory.described_context_byte {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (off : Nat)
    (bounds : off < 64 ∨ (72 ≤ off ∧ off < 200)) :
    (described s).mem.read (s.regs.get .rdi + BitVec.ofNat 64 off) =
      s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 off) := by
  let p := s.regs.get .rdi + BitVec.ofNat 64 off
  let point := regionSlice (contextRegion s) off 1
  let countField := regionSlice (contextRegion s) 64 8
  have within : off + 1 ≤ (contextRegion s).bytes := by change off + 1 ≤ 200; omega
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have seen : point.Contains p := by
    have h := caller_region_contains_offset point (regionSlice_valid _ _ _ caller.contextValid within) 0 (by change 0 < 1; decide)
    simpa only [BitVec.add_zero] using h
  have ctx := regionSlice_inside _ _ _ caller.contextValid within p seen
  refine described_bytes caller.opening p (caller.save_away p (fun h => caller.contextFrame p ⟨ctx, h⟩)) ?_
  apply caller_outside_delta countField (regionSlice_valid _ _ _ caller.contextValid cf)
  intro h
  rcases bounds with left | right
  · exact regionSlices_disjoint _ _ _ _ _ caller.contextValid (by omega : off + 1 ≤ 64) cf p ⟨seen, h⟩
  · exact regionSlices_disjoint _ _ _ _ _ caller.contextValid right.1 within p ⟨h, seen⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem CallerMemory.first_refill_chain {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    (readInput (byteView (refillBlockStart s (refillCount s)).mem) ctx).chain =
      compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1) := by
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  let t := afterSkip s
  let n := refillCount s
  let k := fillCount s
  let stage := refillGateDone t n
  let core := refillCompressor t n
  let out := refillBlockStart s n
  let prior := pending input message.bytes.data
  let dst := refillDestinationRegion s
  let stores := regionSlice (frameRegion s) 704 16
  have sf : 704 + 16 ≤ (frameRegion s).bytes := by change 720 ≤ 768; decide
  have g := caller.refill_entry active
  have full := caller.full_refill_plan active enough
  obtain ⟨fx, _⟩ := refill_routed_effect full.refill
  obtain ⟨df, _, edge⟩ := caller.refill_context_geometry
  have entered := (BufferSite.refill.enter_replays full.compressor.pc full.compressor.live
    full.compressor.args full.compressor.count full.compressor.call).2.2
  have coreCtx : core.regs.get .rdi = ctx := entered.context.trans (fx.context.trans g.context)
  have coreData : core.regs.get .rsi = ctx + 72#64 :=
    entered.data.trans (congrArg (· + 72#64) (fx.context.trans g.context))
  have stageSP := fx.stack.trans g.stack
  have storesAway (off : Nat) (within : off < 200) :
      ¬ stores.Contains (ctx + BitVec.ofNat 64 off) := by
    intro h
    exact caller.contextFrame _ ⟨caller_region_contains_offset _ caller.contextValid off within,
      regionSlice_inside _ _ _ caller.frameValid sf _ h⟩
  have ctxBefore (off : Nat) (within : off < 200) :
      core.mem.read (ctx + BitVec.ofNat 64 off) = stage.mem.read (ctx + BitVec.ofNat 64 off) :=
    caller.buffer_stage_preserved full.compressor stageSP _ (storesAway off within)
  have orig (off : Nat) (small : off < 64 ∨ 72 ≤ off ∧ off < 72 + k) :
      core.mem.read (ctx + BitVec.ofNat 64 off) = s.mem.read (ctx + BitVec.ofNat 64 off) := by
    have kBound : k < 128 := by change fillCount s < 128; rw [fillCount_mod]; exact Nat.mod_lt _ (by decide)
    let p := ctx + BitVec.ofNat 64 off
    let point := regionSlice (contextRegion s) off 1
    have bf : off + 1 ≤ (contextRegion s).bytes := by change off + 1 ≤ 200; omega
    have seen : point.Contains p := by
      have h := caller_region_contains_offset point (regionSlice_valid _ _ _ caller.contextValid bf) 0 (by change 0 < 1; decide)
      simpa only [BitVec.add_zero] using h
    have noDest : ¬ dst.Contains p := by
      intro h
      exact regionSlices_disjoint _ _ _ _ _ caller.contextValid (by omega : off + 1 ≤ 72 + k) df p ⟨seen, h⟩
    exact (ctxBefore off (by omega)).trans
      ((caller.refill_copy_preserved active p noDest).trans (caller.described_context_byte off (by omega)))
  have seed : inputHash core = input.chain :=
    inputHash_of_context coreCtx (fun j hj => orig j (.inl hj))
  have kEq : input.tail.toArray.size = k := input_tail_size s
  have enoughBytes : 128 ≤ prior.size := by
    change 128 ≤ (pending input message.bytes.data).size
    rw [pending, Array.size_append, kEq]
    change 128 ≤ fillCount s + message.bytes.size
    rw [← caller.payload_count]
    exact enough
  have nEq : k + n = 128 := full_refill_count enough
  have sample : (snapshot core 1#64).data = segmentBytes prior 0 128 := by
    apply Vector.ext
    intro j bound
    have width : j < 128 := bound
    have priorBound : j < prior.size := by omega
    apply UInt8.toBitVec_inj.mp
    have lhs : (snapshot core 1#64).data[j].toBitVec =
        core.mem.read (ctx + 72#64 + BitVec.ofNat 64 j) := by
      change (readBytes (byteView core.mem) (core.regs.get .rsi) 128)[j].toBitVec = _
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read, coreData]
    have rhs : (segmentBytes prior 0 128)[j].toBitVec = prior[j].toBitVec := by
      simp only [segmentBytes, Vector.getElem_ofFn, Nat.zero_add]
      exact congrArg UInt8.toBitVec (getElem!_pos prior j priorBound)
    have eq : core.mem.read (ctx + 72#64 + BitVec.ofNat 64 j) = prior[j].toBitVec := by
      by_cases buffered : j < k
      · have same := orig (72 + j) (.inr ⟨by omega, by omega⟩)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
        rw [same]
        have selected : prior[j] = input.tail.toArray[j]'(by rw [kEq]; exact buffered) := by
          unfold prior pending
          exact Array.getElem_append_left (by rw [kEq]; exact buffered)
        rw [selected]
        change _ = ((readBytes (byteView s.mem) (ctx + 72#64) (input.count.toNat % 128)).toArray[j]'_).toBitVec
        simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
      · let i := j - k
        have used : i < n := by omega
        have raw : i < message.bytes.size := by
          have le : n ≤ (updateLengthWord s).toNat := Nat.min_le_left _ _
          rw [caller.payload_count] at le
          omega
        have addr : ctx + 72#64 + BitVec.ofNat 64 j =
            t.regs.get .rbx + 72#64 + t.regs.get .r13 + BitVec.ofNat 64 i := by
          rw [g.context, g.fill, BitVec.add_assoc (ctx + 72#64),
            ← show BitVec.ofNat 64 k = updateCountWord s &&& 127#64 by
              change BitVec.ofNat 64 (updateCountWord s &&& 127#64).toNat = _
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
            ← BitVec.ofNat_add]
          rw [show k + i = j by omega]
        let p := s.regs.get .rsi + BitVec.ofNat 64 (message.offset + i)
        have src : t.regs.get .rbp + BitVec.ofNat 64 i = p := by
          rw [g.source, caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
        have copied : stage.mem.read (ctx + 72#64 + BitVec.ofNat 64 j) = (described s).mem.read p := by
          rw [addr, ← src, ← g.memory]
          exact fx.copied i used
        have original := caller.encoded.bytes ⟨i, raw⟩
        rw [byteView_read] at original
        have inside := caller.descriptor_byte i raw
        have kept := described_bytes caller.opening p (caller.save_away p (fun h => caller.frameDescriptor p ⟨h, inside⟩))
          (caller.count_away p (fun h => caller.contextDescriptor p ⟨h, inside⟩))
        have before := ctxBefore (72 + j) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at before
        rw [before, copied, kept, original]
        have atIndex : input.tail.toArray.size + i = j := by rw [kEq]; omega
        have selected : prior[j]! = message.bytes.data[i]! := by
          change (pending input message.bytes.data)[j]! = _
          rw [← atIndex]
          exact Crypto.Reference.SHA512Update.pending_message_byte input message.bytes.data i raw
        rw [← getElem!_pos prior j priorBound, selected, getElem!_pos message.bytes.data _ raw,
          getElem!_pos message.bytes _ raw]
        rfl
    exact lhs.trans (eq.trans rhs.symm)
  have blocks : argumentBlocks (snapshot core 1#64) = readBlocks prior 1 := by
    change readBlocks ((snapshot core 1#64).data.toArray) 1 = _
    rw [sample]
    simpa only [Nat.zero_add, readBlocks] using readBlocks_segmentBytes prior 0 1
  have got := compression_chain full.compressor.core.result coreCtx
  obtain ⟨view, position⟩ := full_refill_resume_effect full
  have can : canonical ((refillResume t n).rip + 99#64) = true := by
    rw [position, BitVec.sub_add_cancel, BitVec.add_assoc]
    exact caller.canonicalCode 231 (by decide)
  have mem : out.mem = (refillResume t n).mem := (alignment_gate_effect _ view.live can).2.2.1
  change (readInput (byteView out.mem) ctx).chain = _
  rw [mem]
  apply got.trans
  change compressBlocks (inputHash core) (argumentBlocks (snapshot core 1#64)) = compressBlocks input.chain (readBlocks prior 1)
  rw [seed, blocks]

end Crypto.SHA512Update.X86_64
