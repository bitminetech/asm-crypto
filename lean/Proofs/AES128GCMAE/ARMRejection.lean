import Proofs.AES128GCMAE.ARMContract
import Proofs.AES128GCMAE.ARMReplay
import Proofs.AES128CTR.ARM64EncryptRegions

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.Baseline (Region CallAccess)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent caller_outside_delta caller_region_read
  caller_region_write caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice regionSlice_inside)
open Crypto.Poly1305.ARM64 (Replay routineImage localInstruction)
open Crypto.AES128CTR.ARM64 (alignment_mask)
open Crypto.Reference (ByteList gcmAE_reject gcmRequired)

private def savedArea (s : State) : Region := stackRegion s.sp 96

private theorem saved_subset {base : Addr} (call : Invocation base) (p : Addr) (inside : (savedArea call.cpu).Contains p) :
    (callStack call.cpu).Contains p := by
  have position : call.cpu.sp - 96#64 = call.cpu.sp - 1536#64 + 1440#64 := by bv_omega
  have shape : savedArea call.cpu = regionSlice (callStack call.cpu) 1440 96 := by
    change (⟨call.cpu.sp - 96#64, 96⟩ : Region) = ⟨call.cpu.sp - 1536#64 + 1440#64, 96⟩
    rw [position]
  rw [shape] at inside
  exact regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 + 96 ≤ 1536; decide) p inside

private theorem save_valid {base : Addr} (call : Invocation base) : (savedArea call.cpu).Valid :=
  stackRegion_valid _ _ (by have := call.stackAvailable; omega)

theorem input_count {base : Addr} (call : Invocation base) : (entryCount call.cpu).toNat = call.plaintext.bytes.size := by
  have layout := call.inputLayout
  have accessible := call.inputSize
  have valid := call.inputAccess.valid
  change (inputBuffer call.cpu call.inputExtent).base.toNat + call.inputExtent ≤ 2 ^ 64 at valid
  unfold ByteList.WellFormed at layout
  have bounded : call.plaintext.bytes.size < 2 ^ 64 := by omega
  unfold entryCount
  rw [show call.cpu.mem.read64 (call.cpu.readReg64 .x2 + 16#64) = BitVec.ofNat 64 call.plaintext.bytes.size from call.inputEncoding.count,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]

theorem entry_access {base : Addr} (call : Invocation base) : RejectionAccess call.cpu := by
  let s := call.cpu
  have enough : 96 ≤ s.sp.toNat := Nat.le_trans (by decide : 96 ≤ 1536) call.stackAvailable
  have aligned : (savedFrame s).toNat % 16 = 0 := stackRegion_aligned _ _ call.stackAligned (by decide) enough
  have inputHeader : 24 ≤ call.inputExtent := by have := call.inputLayout.1; have := call.inputLayout.2.2.1; have := call.inputSize; omega
  have reads (p : Addr) (inside : (savedArea s).Contains p) := call.stackAccess.bytes p (saved_subset call p inside)
  have writes (p : Addr) (inside : (savedArea s).Contains p) := call.stackAccess.writes p (saved_subset call p inside)
  refine ⟨?_, alignment_mask aligned, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact beq_iff_eq.mpr (alignment_mask call.stackAligned)
  · intro i
    exact caller_region_write s.mem _ (save_valid call) writes (8 * i.val) 8 (by change _ ≤ 96; have := i.isLt; omega)
  · intro i
    exact caller_region_read s.mem _ (save_valid call) reads (8 * i.val) 8 (by change _ ≤ 96; have := i.isLt; omega)
  · exact caller_region_read s.mem _ call.inputAccess.valid call.inputAccess.bytes 16 8 inputHeader
  · simpa only [outputBuffer, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read s.mem _ call.outputAccess.valid call.outputAccess.bytes 0 8 call.headers
  · intro i
    apply caller_outside_delta _ (save_valid call)
    intro inside
    apply call.separate _ (.inl (saved_subset call _ inside))
    apply Or.inr; apply Or.inr; apply Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.inputAccess.valid _ (by change 16 + i.val < call.inputExtent; have := i.isLt; omega)
  · intro i
    apply caller_outside_delta _ (save_valid call)
    intro inside
    apply call.stackOutput _ ⟨saved_subset call _ inside, ?_⟩
    exact caller_region_contains_offset _ call.outputAccess.valid _ (by
      change i.val < call.outputExtent
      have := i.isLt
      have := call.headers
      omega)

private theorem reject_local (under : Bool) : (rejectPath under).all localInstruction = true := by
  cases under <;> decide +kernel

set_option maxRecDepth 9000 in
theorem reject_native {base : Addr} (call : Invocation base) (short : (entryCapacity call.cpu).toNat < gcmRequired call.plaintext) :
    let code := rejectPath (decide ((entryCapacity call.cpu).toNat < 40))
    ∃ events out, Replay ((routineImage instructions) base) call.cpu code events out ∧
      Result call out ∧ ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) := by
  have wordCheck : (entryCapacity call.cpu).toNat < 40 + (entryCount call.cpu).toNat := by
    rw [input_count call]
    unfold gcmRequired at short
    omega
  have grants := entry_access call
  obtain ⟨events, replay⟩ := rejection_replay base call.cpu grants wordCheck call.pc call.live call.images.wrapper
  obtain ⟨_, status, pc, sp, live, _, saved, memory⟩ := reject_execution_effect call.cpu grants wordCheck
  have reference : call.reference = (1, none) := gcmAE_reject _ _ _ _ _ short
  refine ⟨events, _, replay, ⟨⟨pc, sp, live.trans call.live, saved⟩, ?_, ?_, ?_⟩,
    replay.borrowed_accesses (reject_local _) call.permissions⟩
  · rw [reference]
    exact status
  · intro value mismatch
    rw [reference] at mismatch
    contradiction
  · intro p _ away _
    apply memory
    exact caller_outside_delta _ (save_valid call) p (fun used => away (saved_subset call p used))

end Crypto.AES128GCMAE.ARM64
