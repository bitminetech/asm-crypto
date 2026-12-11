import Proofs.SHA512Update.RISCV64TailAdmission
import Proofs.SHA512Update.ARM64RefillReference
import Proofs.SHA512Update.RISCV64Ambient

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (caller_enter_execution savedBase)
open Crypto.SHA512Block.RISCV64 (seedUpdateInput)
open Crypto.SHA512Blocks.RISCV64.Caller (tailEnd tailReturned gateEffect)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512Update.ARM64 (readInput StateMatches read_chain_word short_reference_chain short_reference_tail)
open Crypto.Reference.SHA512Update (pending count tail chain ethLibChain updateByteList seeded_chain_agrees pending_remainder)
open Crypto.ChaCha20 (readBytes)

theorem CallerMemory.payload_count {base s message extent}
    (c : CallerMemory base s message extent) : (messageCount s).toNat = message.bytes.size := by
  have h := c.descriptorRAM.2
  have bound := c.fits
  have bytes := c.layout.2.2.2
  have offset := c.layout.2.2.1
  rw [messageCount, c.encoded.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem CallerMemory.payload_source {base s message extent}
    (c : CallerMemory base s message extent) : seedUpdateInput s = s.reg 11#5 + BitVec.ofNat 64 message.offset := by
  unfold seedUpdateInput
  rw [c.encoded.offset]

theorem CallerMemory.count_gap {base s message extent}
    (c : CallerMemory base s message extent) (p : Addr) (away : ¬ (contextRegion s).Contains p) :
    8 ≤ (p - (s.reg 10#5 + 64#64)).toNat :=
  caller_outside_delta (regionSlice (contextRegion s) 64 8)
    (regionSlice_valid _ _ _ c.context_valid (by change 72 ≤ 200; decide)) p
    (fun h => away (regionSlice_inside _ _ _ c.context_valid (by change 72 ≤ 200; decide) _ h))

theorem CallerMemory.saved_word {base s message extent}
    (c : CallerMemory base s message extent) (i : Fin 13) :
    (described s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have opening := (described_replays (scope := updateScope base s extent) c.opening).2
  have frame := (caller_enter_execution s 0).2.2
  have original : (opened s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
    rw [show (opened s).mem = _ from frame]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  rw [← original, opening.memory]
  apply read64_eq_of_cells
  intro j
  have same : savedBase s = (stackRegion s).base + BitVec.ofNat 64 752 := by
    change s.reg 2#5 - 112#64 = s.reg 2#5 - 864#64 + 752#64
    bv_omega
  have within : (stackRegion s).Contains (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
    rw [same, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.stack_valid _
      (by change 752 + (8 * i.val + j.val) < 864; have := i.isLt; have := j.isLt; omega)
  exact Crypto.SHA512Blocks.RISCV64.Caller.preservesOtherWord _ _ _ _
    (c.count_gap _ (fun h => c.contextStack _ ⟨h, within⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem CallerMemory.fresh_short_result {base s message extent}
    (c : CallerMemory base s message extent) (fresh : fill s = 0#64) (short : messageCount s >>> 7 = 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let n := (messageCount s).toNat
    let out := tailReturned (afterGate s) n
    BorrowedPhase (updateScope base s extent).protected s out ∧ ReturnResult s (tailEnd (afterGate s) n) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) := by
  let ctx := s.reg 10#5
  let input := readInput s.mem ctx
  let n := (messageCount s).toNat
  let stage := afterGate s
  let out := tailReturned stage n
  let dst := regionSlice (contextRegion s) 72 n
  let counted := regionSlice (contextRegion s) 64 8
  have size : n = message.bytes.size := c.payload_count
  have small : n < 128 := by
    have h := congrArg BitVec.toNat short
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
    change n / 128 = 0 at h
    omega
  have trial := gate_from_fresh (scope := updateScope base s extent) c.opening fresh (c.fresh_gate_admission fresh)
  obtain ⟨front, cursor, stack, context, src, length, _⟩ := trial
  obtain ⟨events, path⟩ := BorrowedPhase.fromPoly (front c.permissions)
  have mem : stage.mem = (described s).mem := (gateEffect (described s)).2.2.2.2.2.1
  have g : TailSite base s stage message 0 n := by
    refine ⟨cursor.trans (congrArg (base + ·) (if_pos short)), context, stack, ?_, ?_, by simpa only [Nat.zero_add] using size.le, small, ?_⟩
    · rw [Nat.add_zero]
      exact src.trans c.payload_source
    · apply BitVec.eq_of_toNat_eq
      rw [length, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    · intro i
      rw [mem, stack]
      exact c.saved_word i
  have admitted := c.tail_admission g path
  have df : 72 + n ≤ (contextRegion s).bytes := by change 72 + n ≤ 200; omega
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  have dv := regionSlice_valid _ _ _ c.context_valid df
  have cv := regionSlice_valid _ _ _ c.context_valid cf
  have incoming (i : Fin n) :
      104 ≤ (seedUpdateInput s + BitVec.ofNat 64 i.val - savedBase s).toNat ∧
      8 ≤ (seedUpdateInput s + BitVec.ofNat 64 i.val - (ctx + 64#64)).toNat := by
    let p := seedUpdateInput s + BitVec.ofNat 64 i.val
    have inside : (descriptorRegion s extent).Contains p := by
      dsimp only [p]
      rw [c.payload_source, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.descriptor_valid _ (by
        change message.offset + i.val < extent
        have off := c.layout.2.2.1
        have payload := c.layout.2.2.2
        have fit := c.fits
        have idx := i.isLt
        omega)
    exact ⟨c.save_gap p (fun h => c.stackDescriptor p ⟨h, inside⟩),
      c.count_gap p (fun h => c.contextDescriptor p ⟨h, inside⟩)⟩
  obtain ⟨replay, abi, word, bytes, frame⟩ := no_buffer_no_blocks (scope := updateScope base s extent)
    c.opening fresh short (c.fresh_gate_admission fresh) admitted.plan admitted.apart admitted.stack
    c.returnEven admitted.saved incoming
  have nmem : input.count.toNat % 128 = 0 := by
    have h := congrArg BitVec.toNat fresh
    rw [fill, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  have noTail : input.tail.toArray = #[] := Array.eq_empty_of_size_eq_zero (by rwa [Vector.size_toArray])
  have pend : pending input message.bytes.data = message.bytes.data := by rw [pending, noTail, Array.empty_append]
  have refShort : (pending input message.bytes.data).size < 128 := by rw [pend]; change message.bytes.size < 128; omega
  have countEq : (readInput out.mem ctx).count = count input message.bytes.data := by
    change out.mem.read64 (ctx + 64#64) = _
    rw [word]
    change oldCount s + messageCount s = oldCount s + BitVec.ofNat 64 message.bytes.size
    exact congrArg (oldCount s + ·) c.encoded.count
  have refTail : (tail input message.bytes.data fit).toArray = message.bytes.data :=
    (short_reference_tail input message.bytes.data fit refShort).trans pend
  have hash : (readInput out.mem ctx).chain = chain input message.bytes.data := by
    rw [short_reference_chain input message.bytes.data refShort]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let w : Fin 8 := ⟨i, hi⟩
    change (readInput out.mem ctx).chain.words.get w = input.chain.words.get w
    rw [read_chain_word, read_chain_word]
    apply read64_eq_of_cells
    intro j
    let ha := regionSlice (contextRegion s) 0 64
    have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := ctx + BitVec.ofNat 64 (8 * w.val + j.val)
    have inHash : ha.Contains p := by
      have h := caller_region_contains_offset ha (regionSlice_valid _ _ _ c.context_valid hf) (8 * w.val + j.val)
        (by change 8 * w.val + j.val < 64; have := w.isLt; have := j.isLt; omega)
      rw [show ha.base = ctx from BitVec.add_zero _] at h
      exact h
    have inCtx := regionSlice_inside _ _ _ c.context_valid hf p inHash
    exact frame p (c.save_gap p (fun h => c.contextStack p ⟨inCtx, h⟩))
      (caller_outside_delta counted cv p (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid
        (by decide : 0 + 64 ≤ 64) cf p ⟨inHash, h⟩))
      (caller_outside_delta dst dv p (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid
        (by decide : 0 + 64 ≤ 72) df p ⟨inHash, h⟩))
  have rem : (readInput out.mem ctx).count.toNat % 128 = n := by
    rw [countEq, ← pending_remainder input message.bytes.data fit, pend]
    change message.bytes.size % 128 = n
    rw [← size, Nat.mod_eq_of_lt small]
  have residual : (readInput out.mem ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    rw [refTail]
    apply Array.ext
    · rw [Vector.size_toArray, rem, size]; rfl
    · intro i lhs rhs
      have idx : i < n := by rwa [size]
      apply UInt8.toBitVec_inj.mp
      change ((readBytes out.mem (ctx + 72#64) ((readInput out.mem ctx).count.toNat % 128)).toArray[i]'lhs).toBitVec = _
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [bytes ⟨i, idx⟩, c.payload_source, BitVec.add_assoc, ← BitVec.ofNat_add]
      have ref := c.encoded.bytes ⟨i, rhs⟩
      change _ = message.bytes[i]!.toBitVec at ref
      rw [getElem!_pos message.bytes i rhs] at ref
      exact ref
  exact ⟨BorrowedPhase.fromPoly (replay c.permissions), abi, ⟨hash, countEq, residual⟩,
    hash.trans (seeded_chain_agrees _ _).symm, fun p away =>
      frame p (c.save_gap p (fun h => away (.inr h)))
        (c.count_gap p (fun h => away (.inl h)))
        (caller_outside_delta dst dv p (fun h => away (.inl (regionSlice_inside _ _ _ c.context_valid df p h))))⟩

end Crypto.SHA512Update.RISCV64
