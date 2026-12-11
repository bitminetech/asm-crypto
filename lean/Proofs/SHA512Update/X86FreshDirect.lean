import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86DirectFrame
import Proofs.SHA512Update.ARM64FreshTail

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64 (addresses frame returned snapshot argumentBlocks CompressorResult)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdatePath tailCopied tailReturned)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (fragment_keepsOtherText)
open Crypto.X86_64.FieldReplay (loaded)

def freshBlockCount (s : Cpu) := updateLengthWord s >>> 7
def freshBlockBytes (s : Cpu) := 128 * (freshBlockCount s).toNat
def freshResidual (s : Cpu) := (updateLengthWord s).toNat % 128

theorem freshBlockCount_nat (s : Cpu) : (freshBlockCount s).toNat = (updateLengthWord s).toNat / 128 := by
  rw [freshBlockCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem freshBlockBytes_tail (s : Cpu) : freshBlockBytes s + freshResidual s = (updateLengthWord s).toNat := by
  rw [freshBlockBytes, freshBlockCount_nat, freshResidual]
  omega

theorem freshBlockBytes_val (s : Cpu) : freshBlockCount s <<< 7 = BitVec.ofNat 64 (freshBlockBytes s) := by
  apply BitVec.eq_of_toNat_eq
  rw [show freshBlockBytes s = 128 * ((updateLengthWord s).toNat / 128) by rw [freshBlockBytes, freshBlockCount_nat],
    freshBlockCount, Crypto.SHA512Update.ARM64.shifted_blocks, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have b := (updateLengthWord s).isLt
  exact (show 128 * ((updateLengthWord s).toNat / 128) < 2^64 by omega)

theorem residual_mask (w : Val) : w &&& 127#64 = BitVec.ofNat 64 (w.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt w.toNat (by decide : 0 < 128); omega)).symm

def freshCore (s : Cpu) := directTarget (afterGate s)
def freshBlockEnd (s : Cpu) := returned (freshBlockCount s).toNat (freshCore s)

structure FreshDirect (base : Val) (rights : Authority) (s : Cpu) : Prop where
  admitted : DirectAdmission base rights s (afterGate s)
  count : (afterGate s).regs.get .rdx = freshBlockCount s
  stack : (afterGate s).regs.get .rsp = s.regs.get .rsp - 56#64
  context : (afterGate s).regs.get .rbx = s.regs.get .rdi
  source : (afterGate s).regs.get .rbp = s.regs.get .rsi + updateOffsetWord s
  length : (afterGate s).regs.get .r12 = updateLengthWord s
  beforeMemory : (afterGate s).mem = (described s).mem
  front : RepairedUpdatePath base rights s (afterGate s)

set_option maxRecDepth 8192 in
theorem CallerMemory.fresh_direct_plan {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (empty : updateCountWord s &&& 127#64 = 0#64)
    (nonzero : freshBlockCount s ≠ 0#64) :
    FreshDirect base rights s := by
  let t := afterGate s
  have setup := caller.fresh_gate empty
  obtain ⟨path, pc, live, stack, ctx, src, length, count, memory⟩ := gate_from_fresh setup
  have nz : updateLengthWord s >>> 7 ≠ 0#64 := nonzero
  rw [if_neg nz] at pc
  have text := fragment_keepsOtherText setup.gate caller.image_authority
    (fragment_keepsOtherText setup.skip caller.image_authority
      (fragment_keepsOtherText setup.opening.descriptor caller.image_authority
        (fragment_keepsOtherText setup.opening.save caller.image_authority caller.updateCode)))
  have srcWord : t.regs.get .rbp = s.regs.get .rsi + BitVec.ofNat 64 (message.offset + 0) := by
    rw [show t.regs.get .rbp = _ from src, caller.offsetWord, Nat.add_zero]
  have align : (t.regs.get .rbp).toNat % 8 = 0 := by
    rw [srcWord, BitVec.toNat_add, Nat.add_zero, BitVec.toNat_ofNat]
    have descriptor := caller.descriptorAligned
    have offset := caller.layout.2.1
    have size : message.offset < 2^64 := by
      have := caller.layout.2.2.1
      have := caller.messageFits
      have := caller.extentFits
      omega
    rw [Nat.mod_eq_of_lt size]
    omega
  have fits : 0 + 128 * (t.regs.get .rdx).toNat ≤ message.bytes.size := by
    rw [show t.regs.get .rdx = freshBlockCount s from count, freshBlockCount_nat, caller.payload_count]
    omega
  have image (p : Val) (inside : (codeRegion base).Contains p) : t.mem.read p = s.mem.read p := by
    rw [memory]
    exact described_bytes caller.opening p (caller.save_away p (fun h => caller.frameCode p ⟨h, inside⟩))
      (caller.count_away p (fun h => caller.contextCode p ⟨h, inside⟩))
  exact ⟨caller.direct_admission t 0 pc live text stack ctx srcWord align fits image,
    count, stack, ctx, src, length, memory, path⟩

theorem CallerMemory.fresh_block_end_preserved {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : FreshDirect base rights s) (p : Val)
    (noFrame : ¬ (regionSlice (frameRegion s) 8 712).Contains p)
    (noHash : ¬ (regionSlice (contextRegion s) 0 64).Contains p) :
    (freshBlockEnd s).mem.read p = (described s).mem.read p := by
  have h := caller.direct_return_preserved g.admitted g.stack g.context p noFrame noHash
  rw [g.count, g.beforeMemory] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CallerMemory.fresh_direct_tail {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : FreshDirect base rights s) :
    TailSite base s (freshBlockEnd s) message (freshBlockBytes s) (freshResidual s) := by
  let out := freshBlockEnd s
  let hash := regionSlice (contextRegion s) 0 64
  let changed := regionSlice (frameRegion s) 8 712
  have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
  have cf : 8 + 712 ≤ (frameRegion s).bytes := by change 720 ≤ 768; decide
  have sf : 720 + 48 ≤ (frameRegion s).bytes := by change 768 ≤ 768; decide
  have stage := direct_return_view g.admitted
  rw [g.count] at stage
  change DirectReturnView base (afterGate s) out at stage
  have text : loaded update base out := by
    intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    let p := base + BitVec.ofNat 64 i
    have inside := caller_region_contains_offset _ caller.codeValid i (by change i < 2384; omega)
    have changedAway : ¬ changed.Contains p := fun h =>
      caller.frameCode p ⟨regionSlice_inside _ _ _ caller.frameValid cf p h, inside⟩
    have contextAway : ¬ (contextRegion s).Contains p := fun h => caller.contextCode p ⟨h, inside⟩
    have frameAway : ¬ (frameRegion s).Contains p := fun h => caller.frameCode p ⟨h, inside⟩
    have hashAway : ¬ hash.Contains p := fun h => contextAway (regionSlice_inside _ _ _ caller.contextValid hf p h)
    have same := caller.fresh_block_end_preserved g p changedAway hashAway
    exact (congrArg UInt8.ofBitVec (same.trans (described_bytes caller.opening p (caller.save_away p frameAway)
      (caller.count_away p contextAway)))).trans (caller.updateCode i fit)
  refine ⟨stage.pc, stage.live, text, stage.stack.trans g.stack, stage.context.trans g.context, ?_, ?_,
    Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
  · rw [stage.source, g.source, g.count, caller.offsetWord, freshBlockBytes_val, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [freshBlockBytes_tail, caller.payload_count]
  · rw [stage.remaining, g.length, residual_mask, freshResidual]
  · rw [← caller.described_link]
    apply read_qword
    intro j
    let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
    have inside := caller_region_contains_offset _ caller.linkValid j.val j.isLt
    exact caller.fresh_block_end_preserved g p
      (fun h => caller.frameLink p ⟨regionSlice_inside _ _ _ caller.frameValid cf p h, inside⟩)
      (fun h => caller.contextLink p ⟨regionSlice_inside _ _ _ caller.contextValid hf p h, inside⟩)
  · intro i
    change out.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    rw [← caller.described_saved i]
    apply read_qword
    intro j
    let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have inside : (regionSlice (frameRegion s) 720 48).Contains p := by
      change (regionSlice (frameRegion s) 720 48).Contains (savedBase s + _ + _)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact save_slice s ▸ caller_region_contains_offset _ (save_slice s ▸ regionSlice_valid _ _ _ caller.frameValid sf) _
        (by change savedOffset i + j.val < 48; unfold savedOffset; have := i.isLt; have := j.isLt; omega)
    exact caller.fresh_block_end_preserved g p
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.frameValid (by decide : 8 + 712 ≤ 720) sf p ⟨h, inside⟩)
      (fun h => caller.contextFrame p ⟨regionSlice_inside _ _ _ caller.contextValid hf p h,
        regionSlice_inside _ _ _ caller.frameValid sf p inside⟩)


theorem CallerMemory.fresh_direct_bytes {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (empty : updateCountWord s &&& 127#64 = 0#64)
    (nonzero : freshBlockCount s ≠ 0#64) :
    let stage := freshBlockEnd s
    let out := tailReturned stage (freshResidual s)
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s (tailCopied stage (freshResidual s)) out ∧
      CompressorResult (freshCore s) stage (argumentBlocks (snapshot (freshCore s) (freshBlockCount s))) ∧
      (∀ i : Fin (freshResidual s), out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) =
        stage.mem.read (s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 (freshBlockBytes s) + BitVec.ofNat 64 i.val)) ∧
      (∀ p, freshResidual s ≤ (p - (s.regs.get .rdi + 72#64)).toNat → out.mem.read p = stage.mem.read p) := by
  have g := caller.fresh_direct_plan empty nonzero
  have tail := caller.fresh_direct_tail g
  obtain ⟨placed, input, restore⟩ := tail_admission caller tail
  have gate : FreshGate ((base - 176#64) + 176#64) rights s := by
    rw [BitVec.sub_add_cancel]
    exact caller.fresh_gate empty
  have p : Crypto.SHA512Blocks.X86_64.Caller.UpdateTailPlacement ((base - 176#64) + 176#64) rights
      (freshBlockEnd s) (freshResidual s) := by rw [BitVec.sub_add_cancel]; exact placed
  have r : ReturnPlacement ((base - 176#64) + 176#64) rights s
      (tailCopied (freshBlockEnd s) (freshResidual s)) := by rw [BitVec.sub_add_cancel]; exact restore
  obtain ⟨path, abi, core, bytes, outside⟩ := no_buffer_direct_returns gate nonzero g.admitted.place p input r
  exact ⟨path, abi, core, by simpa only [← freshBlockBytes_val] using bytes, outside⟩

end Crypto.SHA512Update.X86_64
