import Proofs.AES128GCMAD.ARMContract
import Proofs.AES128CTR.ARM64EncryptRegions

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.Baseline (Region CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent caller_outside_delta caller_region_read
  caller_region_write caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay routineImage localInstruction callerLeave)
open Crypto.AES128CTR.ARM64 (alignment_mask)
open Crypto.AES128GCMAE.ARM64 (Addr callStack inputBuffer outputBuffer entryCapacity entryCount)
open Crypto.Reference (ByteList gcmAD_short gcmAD_small)

private def savedArea (s : State) : Region := stackRegion s.sp 96

private theorem saved_subset {base : Addr} (call : Invocation base) (p : Addr) (inside : (savedArea call.cpu).Contains p) :
    (callStack call.cpu).Contains p := by
  have position : call.cpu.sp - 96#64 = call.cpu.sp - 1536#64 + 1440#64 := by bv_omega
  have shape : savedArea call.cpu = regionSlice (callStack call.cpu) 1440 96 := by
    change (⟨call.cpu.sp - 96#64, 96⟩ : Region) = ⟨call.cpu.sp - 1536#64 + 1440#64, 96⟩
    rw [position]
  rw [shape] at inside
  exact regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 + 96 ≤ 1536; decide) p inside

private theorem saved_valid {base : Addr} (call : Invocation base) : (savedArea call.cpu).Valid :=
  stackRegion_valid _ _ (by have := call.stackAvailable; omega)

theorem frame_keeps_outside_stack {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬(callStack call.cpu).Contains p) :
    (frameMem call.cpu 96#64).cells p = call.cpu.mem.cells p := by
  apply writeWords_outside
  exact caller_outside_delta _ (saved_valid call) p (fun inside => outside (saved_subset call p inside))

theorem frame_keeps_shared {base : Addr} (call : Invocation base) (p : Addr) (shared : call.scope.shared p) :
    (frameMem call.cpu 96#64).cells p = call.cpu.mem.cells p :=
  frame_keeps_outside_stack call p (fun inside => call.separate p (.inl inside) shared)

theorem input_count {base : Addr} (call : Invocation base) : (entryCount call.cpu).toNat = call.sealed.bytes.size := by
  have layout := call.sealedLayout
  have accessible := call.sealedSize
  have valid := call.sealedAccess.valid
  change (inputBuffer call.cpu call.sealedExtent).base.toNat + call.sealedExtent ≤ 2 ^ 64 at valid
  unfold ByteList.WellFormed at layout
  have bounded : call.sealed.bytes.size < 2 ^ 64 := by omega
  unfold entryCount
  rw [show call.cpu.mem.read64 (call.cpu.readReg64 .x2 + 16#64) = BitVec.ofNat 64 call.sealed.bytes.size from
    call.sealedEncoding.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]

theorem entry_access {base : Addr} (call : Invocation base) : OpenEntryAccess call.cpu := by
  let s := call.cpu
  have enough : 96 ≤ s.sp.toNat := Nat.le_trans (by decide : 96 ≤ 1536) call.stackAvailable
  have aligned : (savedFrame s).toNat % 16 = 0 := stackRegion_aligned _ _ call.stackAligned (by decide) enough
  have inputHeader : 24 ≤ call.sealedExtent := by
    have := call.sealedLayout.1
    have := call.sealedLayout.2.2.1
    have := call.sealedSize
    omega
  have reads (p : Addr) (inside : (savedArea s).Contains p) := call.stackAccess.bytes p (saved_subset call p inside)
  have writes (p : Addr) (inside : (savedArea s).Contains p) := call.stackAccess.writes p (saved_subset call p inside)
  refine ⟨⟨beq_iff_eq.mpr (alignment_mask call.stackAligned), alignment_mask aligned, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    exact caller_region_write s.mem _ (saved_valid call) writes (8 * i.val) 8 (by change _ ≤ 96; have := i.isLt; omega)
  · intro i
    exact caller_region_read s.mem _ (saved_valid call) reads (8 * i.val) 8 (by change _ ≤ 96; have := i.isLt; omega)
  · exact caller_region_read s.mem _ call.sealedAccess.valid call.sealedAccess.bytes 16 8 inputHeader
  · intro i
    apply caller_outside_delta _ (saved_valid call)
    intro inside
    apply call.separate _ (.inl (saved_subset call _ inside))
    apply Or.inr; apply Or.inr; apply Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.sealedAccess.valid _ (by change 16 + i.val < call.sealedExtent; have := i.isLt; omega)
  · simpa only [outputBuffer, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read s.mem _ call.outputAccess.valid call.outputAccess.bytes 0 8 call.headers
  · intro i
    apply caller_outside_delta _ (saved_valid call)
    intro inside
    apply call.stackOutput _ ⟨saved_subset call _ inside, ?_⟩
    exact caller_region_contains_offset _ call.outputAccess.valid _ (by
      change i.val < call.outputExtent
      have := i.isLt
      have := call.headers
      omega)

theorem reject_before_auth_reference {base : Addr} (call : Invocation base)
    (rejected : call.sealed.bytes.size < 16 ∨ (entryCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)) :
    let out := rejectedBeforeAuth call.cpu
    ∃ events, Replay ((routineImage instructions) base) call.cpu (guardCode call.cpu ++ callerLeave locals) events out ∧
      Result call out ∧ ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) := by
  have nativeReject : (entryCount call.cpu).toNat < 16 ∨
      (entryCapacity call.cpu).toNat < 24 + ((entryCount call.cpu).toNat - 16) := by
    simpa only [input_count call] using rejected
  have access := entry_access call
  obtain ⟨events, replay⟩ := rejection_replay base call.cpu access nativeReject call.pc call.live call.images.wrapper
  obtain ⟨_, status, pc, sp, live, _, saved, memory⟩ := reject_before_auth call.cpu access nativeReject
  have refResult : call.reference = (if call.sealed.bytes.size < 16 then 3 else 1, none) := by
    unfold Invocation.reference
    by_cases short : call.sealed.bytes.size < 16
    · rw [if_pos short, gcmAD_short _ _ _ _ _ short]
    · rw [if_neg short, gcmAD_small _ _ _ _ _ (Nat.le_of_not_gt short) (rejected.resolve_left short)]
  have localCode : (guardCode call.cpu ++ callerLeave locals).all localInstruction = true := by
    simp only [List.all_append, guard_code_permitted, Bool.true_and]
    decide +kernel
  refine ⟨events, replay, ⟨⟨pc, sp, live.trans call.live, saved⟩, ?_, ?_, ?_⟩,
    replay.borrowed_accesses localCode call.permissions⟩
  · rw [refResult]
    change (rejectedBeforeAuth call.cpu).readReg64 .x0 = _ at status
    have count : (call.cpu.mem.read64 (call.cpu.readReg64 .x2 + 16#64)).toNat = call.sealed.bytes.size := input_count call
    rw [status, count]
    by_cases short : call.sealed.bytes.size < 16 <;> simp [short]
  · intro value impossible
    rw [refResult] at impossible
    contradiction
  · intro p _ away _
    apply memory
    exact caller_outside_delta _ (saved_valid call) p (fun used => away (saved_subset call p used))

end Crypto.AES128GCMAD.ARM64
