import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86RefillAdmission

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdatePath)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def refillDestination (s : Cpu) := s.regs.get .rdi + 72#64 + (updateCountWord s &&& 127#64)

theorem refillDestination_eq (s : Cpu) :
    refillDestination s = s.regs.get .rdi + BitVec.ofNat 64 (72 + fillCount s) := by
  rw [refillDestination, BitVec.ofNat_add, ← BitVec.add_assoc, fillCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem CallerMemory.refill_context_geometry {base rights s message extent}
    (caller : CallerMemory base rights s message extent) :
    let dst := regionSlice (contextRegion s) (72 + fillCount s) (refillCount s)
    72 + fillCount s + refillCount s ≤ (contextRegion s).bytes ∧ dst.Valid ∧ dst.base = refillDestination s := by
  have small : fillCount s < 128 := by rw [fillCount_mod]; exact Nat.mod_lt _ (by decide)
  have fits : 72 + fillCount s + refillCount s ≤ (contextRegion s).bytes := by
    have bound : refillCount s ≤ 128 - fillCount s := Nat.min_le_right _ _
    change 72 + fillCount s + refillCount s ≤ 200
    omega
  exact ⟨fits, regionSlice_valid _ _ _ caller.contextValid fits, (refillDestination_eq s).symm⟩

theorem CallerMemory.partial_refill_plan {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (short : fillCount s + (updateLengthWord s).toNat < 128) :
    PartialRefill (base - 176#64) rights s (afterSkip s) (refillCount s) := by
  let n := refillCount s
  let t := afterSkip s
  let done := refillGateDone t n
  let dst := regionSlice (contextRegion s) (72 + fillCount s) n
  have g := caller.refill_admission active
  obtain ⟨effect, position⟩ := refill_routed_effect g.copy
  have exactLen : n = (updateLengthWord s).toNat := Nat.min_eq_left (by omega)
  have under : (t.regs.get .r13 + BitVec.ofNat 64 n).toNat < 128 := by
    rw [g.entry.fill, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    change (fillCount s + n) % 2^64 < 128
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have pc : done.rip = base + 211#64 := by
    rw [if_pos under] at position
    simpa only [BitVec.sub_add_cancel] using position
  have dstEq : t.regs.get .rbx + 72#64 + t.regs.get .r13 = refillDestination s := by
    rw [g.entry.context, g.entry.fill, refillDestination]
  obtain ⟨fits, valid, edge⟩ := caller.refill_context_geometry
  have preserved (p : Val) (outside : ¬ (contextRegion s).Contains p) : done.mem.read p = t.mem.read p := by
    apply effect.outside
    rw [dstEq, ← edge]
    exact caller_outside_delta dst valid p (fun hit => outside (regionSlice_inside _ _ _ caller.contextValid fits p hit))
  have close := return_admission caller pc g.text effect.live (effect.stack.trans g.entry.stack) preserved
    (by rw [g.entry.memory]; exact caller.described_link)
    (fun i => by rw [g.entry.memory]; exact caller.described_saved i)
  exact ⟨g.copy, under, by simpa only [BitVec.sub_add_cancel] using close⟩


theorem CallerMemory.partial_refill_bytes {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (short : fillCount s + (updateLengthWord s).toNat < 128) :
    let n := refillCount s
    let site := refillGateDone (afterSkip s) n
    let out := finish site
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s site out ∧
      out.mem.readSize .q (s.regs.get .rdi + 64#64) = updateCountWord s + updateLengthWord s ∧
      (∀ i < n, out.mem.read (refillDestination s + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 i)) ∧
      (∀ p, 48 ≤ (p - savedBase s).toNat → 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat →
        n ≤ (p - refillDestination s).toNat → out.mem.read p = s.mem.read p) := by
  let n := refillCount s
  let t := afterSkip s
  let site := refillGateDone t n
  let out := finish site
  let dst := regionSlice (contextRegion s) (72 + fillCount s) n
  have g := caller.refill_entry active
  have plan := caller.partial_refill_plan active short
  obtain ⟨_, loop, _, _⟩ := refill_routed_matched plan.refill plan.refill rfl rfl rfl
  obtain ⟨fx, _⟩ := refill_routed_effect plan.refill
  obtain ⟨rest, abi⟩ := return_exact plan.close fx.live
  obtain ⟨fits, valid, edge⟩ := caller.refill_context_geometry
  have bound : n ≤ message.bytes.size := by rw [← caller.payload_count]; exact Nat.min_le_left _ _
  have dest : t.regs.get .rbx + 72#64 + t.regs.get .r13 = refillDestination s := by
    rw [g.context, g.fill, refillDestination]
  have stable (p : Val) (outside : ¬ dst.Contains p) : out.mem.read p = (described s).mem.read p := by
    rw [show out.mem = site.mem from abi.memory, ← g.memory]
    apply fx.outside
    rw [dest, ← edge]
    exact caller_outside_delta dst valid p outside
  have initial : RepairedUpdatePath ((base - 176#64) + 176#64) rights s t := by
    rw [BitVec.sub_add_cancel]
    exact g.path
  refine ⟨UpdatePath.trans (update_linked initial) (UpdatePath.trans ⟨_, loop⟩ (update_linked rest)), abi, ?_, ?_, ?_⟩
  · have stored : (described s).mem.readSize .q (s.regs.get .rdi + 64#64) =
        updateCountWord s + updateLengthWord s := by
      rw [(described_replays caller.opening).2.memory, Crypto.X86_64.read64_write64]
    rw [← stored]
    apply read_qword
    intro j
    apply stable
    intro h
    let field := regionSlice (contextRegion s) 64 8
    have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
    have fieldValid := regionSlice_valid _ _ _ caller.contextValid cf
    exact regionSlices_disjoint _ _ _ _ _ caller.contextValid (by omega : 64 + 8 ≤ 72 + fillCount s) fits _
      ⟨caller_region_contains_offset field fieldValid j.val j.isLt, h⟩
  · intro i hi
    have copy := fx.copied i hi
    rw [dest, g.source] at copy
    rw [abi.memory, copy, g.memory]
    have src : (descriptorRegion s extent).Contains (s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 i) := by
      rw [caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller.descriptor_byte _ (by omega)
    exact described_bytes caller.opening _ (caller.save_away _ (fun h => caller.frameDescriptor _ ⟨h, src⟩))
      (caller.count_away _ (fun h => caller.contextDescriptor _ ⟨h, src⟩))
  · intro p frame field copy
    rw [abi.memory]
    have untouched := fx.outside p (by rw [dest]; exact copy)
    rw [untouched, g.memory]
    exact described_bytes caller.opening p frame field

open Crypto.Reference.SHA512Update (pending chain count tail updateByteList ethLibChain seeded_chain_agrees
  pending_remainder)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word StateMatches short_reference_chain short_reference_tail)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ChaCha20 (readBytes)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem CallerMemory.partial_refill_update {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (short : fillCount s + (updateLengthWord s).toNat < 128)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    let site := refillGateDone (afterSkip s) (refillCount s)
    let out := finish site
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s site out ∧
      StateMatches (byteView out.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView out.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p) := by
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  let n := refillCount s
  let k := fillCount s
  let out := finish (refillGateDone (afterSkip s) n)
  obtain ⟨path, abi, stored, bytes, stable⟩ := caller.partial_refill_bytes active short
  obtain ⟨df, dv, edge⟩ := caller.refill_context_geometry
  let dst := regionSlice (contextRegion s) (72 + k) n
  have nLen : n = message.bytes.size := by
    rw [← caller.payload_count]
    exact Nat.min_eq_left (by omega)
  have old : input.count = updateCountWord s := by
    change (byteView s.mem).read64 (s.regs.get .rdi + 64#64) = _
    exact (byteView_read64 _ _).symm
  have newCount : (readInput (byteView out.mem) ctx).count = count input message.bytes.data := by
    change (byteView out.mem).read64 (s.regs.get .rdi + 64#64) = _
    rw [← byteView_read64, stored, count, old, caller.lengthWord]
    rfl
  have tailLen : input.tail.toArray.size = k := by rw [Vector.size_toArray, old]; exact (fillCount_mod s).symm
  have pendingLen : (pending input message.bytes.data).size = k + n := by
    rw [pending, Array.size_append, tailLen, nLen]
    rfl
  have fullBound : k + n < 128 := by rw [nLen, ← caller.payload_count]; exact short
  have shortInput : (pending input message.bytes.data).size < 128 := by rw [pendingLen]; exact fullBound
  have dstGap (p : Val) (h : ¬ dst.Contains p) : n ≤ (p - refillDestination s).toNat := by
    rw [← edge]
    exact caller_outside_delta dst dv p h
  have digest : (readInput (byteView out.mem) ctx).chain = chain input message.bytes.data := by
    rw [short_reference_chain input message.bytes.data shortInput]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (readInput (byteView out.mem) ctx).chain.words.get word = (readInput (byteView s.mem) ctx).chain.words.get word
    rw [read_chain_word, read_chain_word, ← byteView_read64, ← byteView_read64]
    apply read_qword
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let off := 8 * word.val + j.val
    let p := ctx + BitVec.ofNat 64 off
    let hash := regionSlice (contextRegion s) 0 64
    let countField := regionSlice (contextRegion s) 64 8
    have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
    have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
    have lt : off < 64 := by dsimp [off]; have := word.isLt; have := j.isLt; omega
    have seen : hash.Contains p := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ caller.contextValid hf) off lt
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    have inCtx := regionSlice_inside _ _ _ caller.contextValid hf p seen
    have ctxGap : 8 ≤ (p - (ctx + 64#64)).toNat :=
      caller_outside_delta countField (regionSlice_valid _ _ _ caller.contextValid cf) p
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨seen, h⟩)
    exact stable p (caller.save_away p (fun h => caller.contextFrame p ⟨inCtx, h⟩)) ctxGap
      (dstGap p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by omega : 0 + 64 ≤ 72 + k) df p ⟨seen, h⟩))
  have remainder : (count input message.bytes.data).toNat % 128 = k + n := by
    rw [← pending_remainder input message.bytes.data fit, pendingLen, Nat.mod_eq_of_lt fullBound]
  have existing (i : Nat) (hi : i < k) :
      out.mem.read (ctx + 72#64 + BitVec.ofNat 64 i) = s.mem.read (ctx + 72#64 + BitVec.ofNat 64 i) := by
    let p := ctx + 72#64 + BitVec.ofNat 64 i
    let prefixBytes := regionSlice (contextRegion s) 72 k
    let countField := regionSlice (contextRegion s) 64 8
    have pf : 72 + k ≤ (contextRegion s).bytes := by omega
    have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
    have seen : prefixBytes.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid pf) i hi
    have inCtx := regionSlice_inside _ _ _ caller.contextValid pf p seen
    have countGap := caller_outside_delta countField (regionSlice_valid _ _ _ caller.contextValid cf) p
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 64 + 8 ≤ 72) pf p ⟨h, seen⟩)
    exact stable p (caller.save_away p (fun h => caller.contextFrame p ⟨inCtx, h⟩)) countGap
      (dstGap p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (Nat.le_refl (72 + k)) df p ⟨seen, h⟩))
  have residual : (readInput (byteView out.mem) ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    rw [short_reference_tail input message.bytes.data fit shortInput]
    apply Array.ext
    · rw [Vector.size_toArray, show (readInput (byteView out.mem) ctx).count = _ from newCount, remainder, pendingLen]
    · intro i hlo href
      apply UInt8.toBitVec_inj.mp
      change ((readBytes (byteView out.mem) (ctx + 72#64)
        ((readInput (byteView out.mem) ctx).count.toNat % 128)).toArray[i]'hlo).toBitVec = _
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
      by_cases oldByte : i < k
      · have iOld : i < input.tail.toArray.size := tailLen.symm ▸ oldByte
        rw [existing i oldByte]
        have split : (pending input message.bytes.data)[i] = input.tail.toArray[i] := by
          unfold pending
          rw [Array.getElem_append_left iOld]
        rw [split]
        change _ = ((readBytes (byteView s.mem) (ctx + 72#64) (input.count.toNat % 128)).toArray[i]'iOld).toBitVec
        simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
      · have within : i - k < n := by rw [pendingLen] at href; omega
        have atByte : ctx + 72#64 + BitVec.ofNat 64 i = refillDestination s + BitVec.ofNat 64 (i-k) := by
          rw [refillDestination_eq, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (ctx + 72#64),
            ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_gt oldByte)]
        rw [atByte, bytes _ within, caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
        have idx : i - k < message.bytes.size := nLen ▸ within
        have spl : (pending input message.bytes.data)[i] = message.bytes.data[i - k] := by
          unfold pending
          rw [Array.getElem_append_right (by rw [tailLen]; omega)]
          congr 1
          exact congrArg (i - ·) tailLen
        rw [spl]
        have original := caller.encoded.bytes ⟨i - k, idx⟩
        rw [byteView_read] at original
        change _ = message.bytes[i-k]!.toBitVec at original
        rw [original, getElem!_pos message.bytes _ idx]
        rfl
  exact ⟨path, abi, ⟨digest, newCount, residual⟩, digest.trans (seeded_chain_agrees _ _).symm,
    fun p h => stable p (caller.save_away p (fun hit => h (.inr hit))) (caller.count_away p (fun hit => h (.inl hit)))
      (dstGap p (fun hit => h (.inl (regionSlice_inside _ _ _ caller.contextValid df p hit))))⟩

end Crypto.SHA512Update.X86_64
