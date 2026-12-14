import Proofs.KzgChallenge.X86HashEntry

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.Challenge.X86_64.Accelerated

open X86 Crypto.Baseline Crypto.X86_64.SHA
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

variable {image : Image} {base : Val} {s : Cpu}

-- The 136-byte SHA-NI frame ends at the link pushed by CALL.
theorem resources (c : Invocation image base) (fast : image.accelerated = true)
    (abi : HashABI c.cpu s) (loaded : HashLoaded image base s)
    (atTarget : s.rip = callTarget image base true) (live : s.ms = none)
    (encoded : EncodedByteList (byteView s.mem) (s.regs.get .rdi) (message c.blob c.commitment))
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let addr := callTarget image base true
    CallerEntry addr s (message c.blob c.commitment) 131200 c.authority ∧
    (∀ p, protectedBytes addr s 131200 p → (scope image base c.cpu).protected p) ∧
    (∀ p, (borrowScope addr s 131200).exclusive p → (scope image base c.cpu).exclusive p) := by
  let addr := callTarget image base true
  let m := callMemory addr s 131200
  let stack := ownedStack c.cpu
  let work := workRegion c.cpu
  have wmem : work ∈ exclusiveRegions c.cpu := by simp [work, exclusiveRegions]
  have smem : stack ∈ exclusiveRegions c.cpu := by simp [stack, exclusiveRegions]
  have text : m.image = hashRegion image base := by
    simp [m, callMemory, addr, hashRegion, hashBytes, fast]
  have hmem : m.image ∈ sharedRegions image base c.cpu := by rw [text]; simp [sharedRegions]
  have w := c.valid _ (List.mem_append_right _ wmem)
  have f := c.valid _ (List.mem_append_right _ smem)
  have h := c.valid _ (List.mem_append_left _ hmem)
  have input : m.input = hashInput (scratchData c.cpu) := by
    change (⟨s.regs.get .rdi, 131200⟩ : Region) = _
    simp [abi.input, hashInput, regionSlice, workspace]
  have output : m.digest = hashOutput (scratchData c.cpu) :=
    congrArg (fun p : Val => (⟨p, 32⟩ : Region)) abi.output
  have frame : m.frame = regionSlice stack 368 136 := by
    change (⟨s.regs.get .rsp - 136#64, 136⟩ : Region) =
      ⟨c.cpu.regs.get .rsp - 568#64 + 368#64, 136⟩
    rw [abi.stack]
    congr 1
    bv_omega
  have link : returnSlot s = regionSlice stack 504 8 := by
    change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨c.cpu.regs.get .rsp - 568#64 + 504#64, 8⟩
    rw [abi.stack]
    congr 1
    bv_omega
  have iSub (p : Val) (hit : m.input.Contains p) : work.Contains p := by
    rw [input] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have oSub (p : Val) (hit : m.digest.Contains p) : work.Contains p := by
    rw [output] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have fSub (p : Val) (hit : m.frame.Contains p) : stack.Contains p := by
    rw [frame] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 568; decide) p hit
  have lSub (p : Val) (hit : (returnSlot s).Contains p) : stack.Contains p := by
    rw [link] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 568; decide) p hit
  have stores : ∀ p, (borrowScope addr s 131200).exclusive p → (scope image base c.cpu).exclusive p := by
    rintro p (data | saved)
    · exact ⟨_, wmem, oSub p data⟩
    · exact ⟨_, smem, fSub p saved⟩
  have holds : ∀ p, protectedBytes addr s 131200 p → (scope image base c.cpu).protected p := by
    rintro p (((data | code) | owned) | slot)
    · exact .inr ⟨_, wmem, iSub p data⟩
    · exact .inl ⟨_, hmem, code⟩
    · exact .inr (stores p owned)
    · exact .inr ⟨_, smem, lSub p slot⟩
  have aligned : (s.regs.get .rdi).toNat % 8 = 0 := by
    rw [abi.input]
    exact c.aligned work (by simp [work, workRegion])
  have memory : m.Valid (message c.blob c.commitment) c.authority := {
    layout := message_well_formed _ _
    sizeFits := by change 131200 < 2^64; decide
    extent := by change 131200 ≤ 131200; decide
    inputValid := by rw [input]; exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
    digestValid := by rw [output]; exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
    frameValid := by rw [frame]; exact regionSlice_valid _ _ _ f (by change _ ≤ 568; decide)
    imageValid := h
    inputAligned := aligned
    digestAligned := by
      change (s.regs.get .rsi).toNat % 8 = 0
      rw [abi.output, ← abi.input, BitVec.toNat_add]
      change ((s.regs.get .rdi).toNat + 131200) % (2^64) % 8 = 0
      omega
    digestInput := by
      rw [input, output]
      exact fun p hp => hash_regions_disjoint _ w p ⟨hp.2, hp.1⟩
    digestFrame := fun p v => c.stackWork p ⟨fSub p v.2, oSub p v.1⟩
    digestImage := fun p v => c.borrow _ wmem _ hmem p ⟨oSub p v.1, v.2⟩
    frameInput := fun p v => c.stackWork p ⟨fSub p v.1, iSub p v.2⟩
    frameImage := fun p v => c.borrow _ smem _ hmem p ⟨fSub p v.1, v.2⟩
    inputRead := fun p hit => c.readable p (holds p (.inl (.inl (.inl hit))))
    frameRead := fun p hit => c.readable p (holds p (.inl (.inr (.inr hit))))
    imageRead := fun p hit => c.readable p (holds p (.inl (.inl (.inr hit))))
    frameWrite := fun p hit => c.writable p (stores p (.inr hit))
    digestWrite := fun p hit => c.writable p (stores p (.inl hit)) }
  have stackFacts : (s.regs.get .rsp).toNat % 16 = 8 ∧ 136 ≤ (s.regs.get .rsp).toNat := by
    rw [abi.stack, BitVec.toNat_sub]
    change ((2 ^ 64 - 64 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 16 = 8 ∧
      136 ≤ (2 ^ 64 - 64 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64
    have := c.availableStack
    have := c.stackAligned
    have := (c.cpu.regs.get .rsp).isLt
    omega
  refine ⟨{
    memory := memory
    baseAligned := c.hashAlignment fast
    stackAligned := stackFacts.1
    stackAvailable := stackFacts.2
    limit := by rw [message_size]; decide
    loaded := by simpa only [HashLoaded, hashBytes, fast, if_true, ImageLoaded] using loaded
    live := by simp [Cpu.stopped, live]
    pc := atTarget
    canonical := fun p hp => c.canonicalData p (holds p (.inl hp))
    execute := ?_
    slotValid := by rw [link]; exact regionSlice_valid _ _ _ f (by change _ ≤ 568; decide)
    slotOutput := fun p hp => c.stackWork p ⟨lSub p hp.1, oSub p hp.2⟩
    slotRead := fun p hp => ⟨c.readable p (holds p (.inr hp)), c.canonicalData p (holds p (.inr hp))⟩
    returnCanonical := ret
    size := (byteView_read64 _ _).trans encoded.size
    offset := (byteView_read64 _ _).trans encoded.offset
    count := ?_
    bytes := ?_ }, holds, stores⟩
  · intro j hj
    have within : j < Crypto.X86_64.SHA.image.size := hj.trans_le (by decide +kernel)
    exact c.execute m.image (by rw [text]; simp) _ (caller_region_contains_offset _ h j within)
  · rw [byteView_read64]
    change ((byteView s.mem).read64 (s.regs.get .rdi + 16#64)).toNat = _
    rw [encoded.count, BitVec.toNat_ofNat, message_size]
  · intro i
    have arr (a : ByteArray) (n : Nat) : a.get! n = a.data[n]! := by cases a; rfl
    have value := encoded.bytes i
    rw [arr, getElem!_pos _ i.val i.isLt]
    rw [byteView_read, getElem!_pos _ i.val i.isLt] at value
    exact value

#print axioms resources

end Crypto.Kzg.Challenge.X86_64.Accelerated
