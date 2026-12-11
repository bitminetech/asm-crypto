import Proofs.SHA512Update.X86TailAdmission

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller
  (RepairedUpdatePath TailCopyInput UpdateTailPlacement tailCopyStart tailCopied tailReturned)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset enteredFrame frame_saved_memory frame_saved_word store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey.X86_64 (fragment_keepsOtherText)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state)
open Crypto.X86_64 (savedReg)

theorem CallerMemory.save_away {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (p : Val) (outside : ¬ (frameRegion s).Contains p) : 48 ≤ (p - savedBase s).toNat := by
  have sf : 720 + 48 ≤ (frameRegion s).bytes := by change 768 ≤ 768; decide
  have valid : (saveRegion s).Valid := save_slice s ▸ regionSlice_valid _ _ _ caller.frameValid sf
  exact caller_outside_delta _ valid p (fun h =>
    outside (regionSlice_inside _ _ _ caller.frameValid sf p (save_slice s ▸ h)))

theorem CallerMemory.count_away {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (p : Val) (outside : ¬ (contextRegion s).Contains p) : 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat := by
  let field := regionSlice (contextRegion s) 64 8
  have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
  exact caller_outside_delta field (regionSlice_valid _ _ _ caller.contextValid cf) p
    (fun h => outside (regionSlice_inside _ _ _ caller.contextValid cf p h))

theorem CallerMemory.described_saved {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (i : Fin 6) :
    (described s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have code : updateSaved s = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 caller.live
  have before : (updateSaved s).mem = (enteredFrame .entry s).mem := by
    rw [code, (entered_caller_state s 8#64 4).2.2.2,
      frame_saved_memory .entry s]
  rw [← frame_saved_word .entry s i, ← before]
  apply read_qword
  intro j
  rw [(described_replays caller.opening).2.memory]
  apply store64_outside
  apply caller.count_away
  intro h
  have sf : 720 + 48 ≤ (frameRegion s).bytes := by change 768 ≤ 768; decide
  have valid : (saveRegion s).Valid := save_slice s ▸ regionSlice_valid _ _ _ caller.frameValid sf
  let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
  have within : (saveRegion s).Contains p := by
    change (saveRegion s).Contains (savedBase s + _ + _)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _
      (by change savedOffset i + j.val < 48; unfold savedOffset; have := j.isLt; have := i.isLt; omega)
  exact caller.contextFrame p ⟨h, regionSlice_inside _ _ _ caller.frameValid sf p (save_slice s ▸ within)⟩

theorem CallerMemory.described_link {base rights s message extent}
    (caller : CallerMemory base rights s message extent) :
    (described s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply read_qword
  intro j
  let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
  have within : (linkRegion s).Contains p :=
    caller_region_contains_offset _ caller.linkValid j.val j.isLt
  exact described_bytes caller.opening p
    (caller.save_away p (fun h => caller.frameLink p ⟨h, within⟩))
    (caller.count_away p (fun h => caller.contextLink p ⟨h, within⟩))

set_option maxRecDepth 8192 in
theorem CallerMemory.fresh_short_tail {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (empty : updateCountWord s &&& 127#64 = 0#64) (short : updateLengthWord s >>> 7 = 0#64) :
    TailSite base s (afterGate s) message 0 (updateLengthWord s).toNat := by
  have plan := caller.fresh_gate empty
  obtain ⟨_, cursor, live, stack, ctx, source, n, _, mem⟩ := gate_from_fresh plan
  rw [if_pos short] at cursor
  have text := fragment_keepsOtherText plan.gate caller.image_authority
    (fragment_keepsOtherText plan.skip caller.image_authority
      (fragment_keepsOtherText plan.opening.descriptor caller.image_authority
        (fragment_keepsOtherText plan.opening.save caller.image_authority caller.updateCode)))
  have small : (updateLengthWord s).toNat < 128 := by
    have h := congrArg BitVec.toNat short
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
    change (updateLengthWord s).toNat / 128 = 0 at h
    omega
  have count : (afterGate s).regs.get .r12 &&& 127#64 = BitVec.ofNat 64 (updateLengthWord s).toNat := by
    rw [n, BitVec.ofNat_toNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]
    rfl
  refine ⟨cursor, live, text, stack, ctx, ?_, ?_, small, count, ?_, ?_⟩
  · rw [source, caller.offsetWord, Nat.add_zero]
  · rw [caller.payload_count, Nat.zero_add]
  · rw [mem]; exact caller.described_link
  · intro i
    rw [mem]
    exact caller.described_saved i

attribute [local irreducible] seedCopyPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem CallerMemory.fresh_short_bytes {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (empty : updateCountWord s &&& 127#64 = 0#64) (short : updateLengthWord s >>> 7 = 0#64) :
    let n := (updateLengthWord s).toNat
    let out := tailReturned (afterGate s) n
    RepairedUpdatePath base rights s out ∧ ReturnResult s (tailCopied (afterGate s) n) out ∧
      out.mem.readSize .q (s.regs.get .rdi + 64#64) = updateCountWord s + updateLengthWord s ∧
      (∀ i : Fin n, out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read (s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 i.val)) ∧
      (∀ p, 48 ≤ (p - savedBase s).toNat → 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat →
        n ≤ (p - (s.regs.get .rdi + 72#64)).toNat → out.mem.read p = s.mem.read p) := by
  have tail := caller.fresh_short_tail empty short
  obtain ⟨plan, input, restored⟩ := tail_admission caller tail
  have outside (i : Fin (updateLengthWord s).toNat) :
      let p := s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 i.val
      48 ≤ (p - savedBase s).toNat ∧ 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat := by
    let p := s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 i.val
    have seen : (descriptorRegion s extent).Contains p := by
      change (descriptorRegion s extent).Contains (s.regs.get .rsi + updateOffsetWord s + _)
      rw [caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller.descriptor_byte i.val (caller.payload_count ▸ i.isLt)
    exact ⟨caller.save_away p (fun h => caller.frameDescriptor p ⟨h, seen⟩),
      caller.count_away p (fun h => caller.contextDescriptor p ⟨h, seen⟩)⟩
  obtain ⟨path, abi, _, count, copied, frame⟩ :=
    no_buffer_no_blocks (caller.fresh_gate empty) short plan input restored outside
  exact ⟨path, abi, count, copied, frame⟩

end Crypto.SHA512Update.X86_64
