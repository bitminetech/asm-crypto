import Proofs.ARM64.SHANativeCall
import Proofs.Keccak256.MemoryContract
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.ARM64.SHA

open Crypto.Baseline (Address Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.Keccak256 (CallMemory)
open Crypto.Reference (ByteList)

def callMemory (base : Address) (s : Arm64.State) (extent : Nat) : CallMemory where
  input := ⟨s.readReg64 .x0, extent⟩
  digest := ⟨s.readReg64 .x1, 32⟩
  frame := ⟨stackBuffer s, 128⟩
  image := ⟨base, 960⟩

/-- Region-local interpretation of the caller's ownership in the original
machine state. The external authority and the machine may have other grants. -/
structure CallerEntry (base : Address) (s : Arm64.State) (message : ByteList)
    (extent : Nat) (authority : Authority) : Prop where
  memory : (callMemory base s extent).Valid message authority
  encoded : Crypto.HMACSHA256.EncodedByteList s.mem (s.readReg64 .x0) message
  length : message.bytes.size < 2 ^ 61
  stackAligned : s.sp.toNat % 16 = 0
  stackAvailable : 128 ≤ s.sp.toNat
  loaded : (program base).CodeLoaded s.mem
  entry : s.pc = base
  running : s.status = .Running
  readValid : ∀ p, (callMemory base s extent).reads message p →
    authority.readable p → s.mem.canRead p 1 = true
  writeValid : ∀ p, (callMemory base s extent).scope.exclusive p →
    authority.writable p → s.mem.canWrite p 1 = true
  execute : ∀ p, (callMemory base s extent).image.Contains p → authority.executable p

set_option maxRecDepth 16384 in
theorem CallerEntry.native {base : Address} {s : Arm64.State} {message : ByteList}
    {extent : Nat} {authority : Authority} (entry : CallerEntry base s message extent authority) :
    NativeEntry base s message.bytes := by
  let memory := callMemory base s extent
  let valid : memory.Valid message authority := entry.memory
  have header (i : Nat) (fits : i + 8 ≤ 16) :
      s.mem.canRead (memory.header.base + BitVec.ofNat 64 i) 8 = true :=
    caller_region_read _ _ valid.header_valid (fun p h =>
      entry.readValid p (.inl h) (valid.inputRead p (valid.header_inside h))) i 8 fits
  have payload : (memory.payload message).base = payloadAddress s := by
    change s.readReg64 .x0 + BitVec.ofNat 64 message.offset =
      s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64)
    rw [entry.encoded.offset]
  have payloadRead (i n : Nat) (fits : i + n ≤ message.bytes.size) :
      s.mem.canRead (payloadAddress s + BitVec.ofNat 64 i) n = true := by
    rw [← payload]
    exact caller_region_read _ _ valid.payload_valid (fun p h =>
      entry.readValid p (.inr (.inl h)) (valid.inputRead p (valid.payload_inside h))) i n fits
  have imageAt (j : Nat) (hj : j < (program base).code.length) :
      memory.image.Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ valid.imageValid j (by exact hj)
  refine ⟨entry.loaded, entry.running, entry.entry, entry.length, ?_, ?_, entry.encoded.count,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [BitVec.add_zero] using header 0 (by decide)
  · simpa [memory, CallMemory.header, callMemory, BitVec.add_assoc] using header 8 (by decide)
  · have stack : (stackBuffer s).toNat = s.sp.toNat - 128 := by
      rw [stackBuffer, BitVec.toNat_sub]
      change (2^64 - 128 + s.sp.toNat) % 2^64 = _
      have sp := s.sp.isLt
      have available := entry.stackAvailable
      omega
    rw [stack]
    have := entry.stackAvailable
    have := entry.stackAligned
    omega
  · intro j hj
    exact valid.frame_outside (.inr (.inr (imageAt j hj)))
  · intro i
    rw [← payload]
    refine valid.frame_outside (.inl (valid.payload_inside ?_))
    exact caller_region_contains_offset _ valid.payload_valid _ i.isLt
  · intro i
    rw [← payload]
    change s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 message.offset + BitVec.ofNat 64 i.val) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have eq := entry.encoded.bytes i
    rw [getElem!_pos message.bytes i.val i.isLt] at eq
    rw [ByteArray.get!, getElem!_pos _ i.val i.isLt]
    exact eq
  · intro i
    exact payloadRead i.val 1 i.isLt
  · intro j hj
    exact payloadRead (64*j) 64 (by omega)
  · intro j n hj
    exact caller_region_write _ _ valid.frameValid (fun p h =>
      entry.writeValid p (.inr h) (valid.frameWrite p h)) j n hj
  · intro j hj
    exact caller_region_read _ _ valid.frameValid (fun p h =>
      entry.readValid p (.inr (.inr (.inl h))) (valid.frameRead p h)) (64*j) 64
        (by change 64*j+64 ≤ 128; have := (Crypto.ARM64.Imported.paddingBlockCount_bounds message.bytes).2; omega)
  · simpa only [BitVec.add_zero] using caller_region_write _ _ valid.digestValid (fun p h =>
      entry.writeValid p (.inl h) (valid.digestWrite p h)) 0 32 (by exact Nat.le_refl 32)
  · intro j hj
    apply caller_outside_delta memory.digest valid.digestValid
    intro inside
    exact valid.digestImage _ ⟨inside, imageAt j hj⟩

theorem native_typed_first_return {base : Address} {s : Crypto.ARM64.CallFrame.State}
    {message : ByteList} {extent : Nat} {authority : Authority}
    (entry : CallerEntry base s.cpu message extent authority) :
    ∃ out events,
      runFramed base events.length s = some (out, events) ∧
      ObservedSteps base s.cpu out.cpu events true ∧
      NativeResult s.cpu out.cpu message.bytes ∧ out.fpcr = s.fpcr ∧
      (∀ p, ¬ (callMemory base s.cpu extent).frame.Contains p →
        ¬ (callMemory base s.cpu extent).digest.Contains p → out.cpu.mem.cells p = s.cpu.mem.cells p) ∧
      ∃ digest : Vector UInt8 32,
        Crypto.ARM64.Imported.memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x1) = digest.map UInt8.toBitVec ∧
        EthLib.Base.packBytes digest = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes := by
  obtain ⟨out,events,run,observed,result,fpcr,spec⟩ := native_framed_first_return base s message.bytes entry.native
  refine ⟨out,events,run,observed,result,fpcr,?_,spec⟩
  intro p frame digest
  exact result.frame p (caller_outside_delta _ entry.memory.frameValid p frame)
    (caller_outside_delta _ entry.memory.digestValid p digest)

end Crypto.ARM64.SHA
