import Proofs.X86_64.SHAObserved
import Proofs.Keccak256.MemoryContract

namespace Crypto.X86_64.SHA

open X86
open Crypto.Baseline (Authority Region)
open Crypto.Keccak256 (CallMemory)
open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def callMemory (base : Val) (s : Cpu) (extent : Nat) : CallMemory where
  input := ⟨s.regs.get .rdi, extent⟩
  digest := ⟨s.regs.get .rsi, 32⟩
  frame := ⟨stackBuffer s, 136⟩
  image := ⟨base, image.size⟩

def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure CallerEntry (base : Val) (s : Cpu) (message : ByteList) (extent : Nat)
    (authority : Authority) : Prop where
  memory : (callMemory base s extent).Valid message authority
  baseAligned : base.toNat % 16 = 0
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  stackAvailable : 136 ≤ (s.regs.get .rsp).toNat
  limit : message.bytes.size < 2 ^ 61
  loaded : ImageLoaded base s
  live : s.stopped = false
  pc : s.rip = base
  canonical : ∀ p, (callMemory base s extent).scope.protected p → X86.canonical p = true
  execute : ∀ j < functionBytes, authority.executable (base + BitVec.ofNat 64 j)
  slotValid : (returnSlot s).Valid
  slotOutput : (returnSlot s).Disjoint (callMemory base s extent).digest
  slotRead : ∀ p, (returnSlot s).Contains p → authority.readable p ∧ X86.canonical p = true
  returnCanonical : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  size : s.mem.readSize .q (s.regs.get .rdi) = BitVec.ofNat 64 message.size
  offset : s.mem.readSize .q (s.regs.get .rdi + 8) = BitVec.ofNat 64 message.offset
  count : (s.mem.readSize .q (s.regs.get .rdi + 16)).toNat = message.bytes.size
  bytes : ∀ i : Fin message.bytes.size, s.mem.read (s.regs.get .rdi +
    BitVec.ofNat 64 (message.offset + i.val)) = (message.bytes.get! i.val).toBitVec

set_option maxRecDepth 16384 in
theorem CallerEntry.native {base : Val} {s : Cpu} {message : ByteList} {extent : Nat}
    {authority : Authority} (entry : CallerEntry base s message extent authority) :
    NativeEntry base s message.bytes := by
  let mem := callMemory base s extent
  let valid : mem.Valid message authority := entry.memory
  have input (i : Fin message.bytes.size) :
      (mem.payload message).base + BitVec.ofNat 64 i.val =
        payloadAddress s + BitVec.ofNat 64 i.val := by
    simp only [CallMemory.payload, mem, callMemory, payloadAddress, entry.offset]
  have inImage (j : Nat) (hj : j < image.size) :
      mem.image.Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ valid.imageValid j hj
  have inOut (j : Nat) (hj : j < 32) :
      mem.digest.Contains (s.regs.get .rsi + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ valid.digestValid j hj
  have canonicalAt (j : Nat) (hj : j < image.size) : X86.canonical (base + BitVec.ofNat 64 j) = true :=
    entry.canonical _ (.inl (.inr (inImage j hj)))
  have imageLarge : 0x38f < image.size := by decide +kernel
  refine ⟨entry.loaded, entry.live, entry.pc, entry.count, entry.limit, entry.baseAligned,
    ?_, ?_, ?_, ?_, ?_, ?_, entry.returnCanonical, canonicalAt 0x73 (by omega),
    canonicalAt 0x60 (by omega), canonicalAt 0x88 (by omega), canonicalAt 0x37c (by omega),
    canonicalAt 0xd1 (by omega), canonicalAt 0x38f imageLarge⟩
  · have stack : (stackBuffer s).toNat = (s.regs.get .rsp).toNat - 136 := by
      rw [stackBuffer, BitVec.toNat_sub]
      change (2^64 - 136 + (s.regs.get .rsp).toNat) % 2^64 = _
      have rsp := (s.regs.get .rsp).isLt
      have available := entry.stackAvailable
      omega
    rw [stack]
    have := entry.stackAvailable
    have := entry.stackAligned
    omega
  · intro j hj
    exact Nat.le_trans (show 128 ≤ 136 by decide) (valid.frame_outside (.inr (.inr (inImage j hj))))
  · intro i
    rw [← input i]
    refine Nat.le_trans (show 128 ≤ 136 by decide) (valid.frame_outside (.inl (valid.payload_inside ?_)))
    exact caller_region_contains_offset _ valid.payload_valid _ i.isLt
  · intro i
    rw [← input i]
    change s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 message.offset + BitVec.ofNat 64 i.val) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.bytes i
  · intro i hi j hj eq
    exact valid.digestImage _ ⟨inOut j hj, eq ▸ inImage i hi⟩
  · intro i hi j hj eq
    have slot := caller_region_contains_offset _ entry.slotValid i hi
    exact entry.slotOutput _ ⟨slot, eq.symm ▸ inOut j hj⟩

theorem native_typed_first_return {base : Val} {s : Cpu} {message : ByteList} {extent : Nat}
    {authority : Authority} (entry : CallerEntry base s message extent authority) :
    ∃ out events,
      runObserved base (nativeCallCode message.bytes).length s = some (out, events) ∧
      events.map Event.instruction = nativeCallCode message.bytes ∧ NativeResult s out message.bytes ∧
      (∀ p, ¬ (callMemory base s extent).frame.Contains p →
        ¬ (callMemory base s extent).digest.Contains p → out.mem.read p = s.mem.read p) ∧
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes := by
  obtain ⟨out,events,run,tape,result,spec⟩ := native_observed_first_return base s message.bytes entry.native
  refine ⟨out,events,run,tape,result,?_,spec⟩
  intro p frame digest
  apply result.frame p (Nat.le_trans (show 128 ≤ 136 by decide) (caller_outside_delta _ entry.memory.frameValid p frame))
  intro j hj eq
  exact digest (eq ▸ caller_region_contains_offset _ entry.memory.digestValid j hj)

end Crypto.X86_64.SHA
