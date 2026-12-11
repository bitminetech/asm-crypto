import Proofs.Keccak256.ARM64Scheduling
import Proofs.Keccak256.LogicalMemory

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

def callMemory (base : Address) (cpu : Arm64.State) (extent : Nat) : CallMemory where
  input := ⟨cpu.readReg64 .x0, extent⟩
  digest := ⟨cpu.readReg64 .x1, 32⟩
  frame := ⟨frameBase cpu, 400⟩
  image := ⟨base, 0x5c0 + 8 * ROUNDS⟩

structure MemoryEntry (base : Address) (cpu : Arm64.State) (message : Crypto.Reference.ByteList)
    (extent : Nat) (authority : Authority) : Prop where
  memory : (callMemory base cpu extent).Valid message authority
  codeExec : ∀ i < (program base).code.length, authority.executable (base + BitVec.ofNat 64 i)
  codeAligned : base.toNat % 4 = 0
  codeBytes : ∀ i, (within : i < (program base).code.length) →
    cpu.mem.read8 (base + BitVec.ofNat 64 i) = (program base).code[i]
  constants : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x5c0#64) i.val) = RC[i].toBitVec
  stackAligned : ({cpu with sp := frameBase cpu} : Arm64.State).spAligned = true
  stackCapacity : 400 ≤ cpu.sp.toNat
  input : EncodedByteList cpu.mem (cpu.readReg64 .x0) message
  pc : cpu.pc = base
  running : cpu.status = .Running

def logicalState (memory : CallMemory) (message : Crypto.Reference.ByteList) (s : Arm64.State) : Arm64.State :=
  s.setMem (logicalMemory memory message s.mem)

set_option maxRecDepth 32768 in
private theorem code_length (base : Address) : (program base).code.length = 0x5bc := by
  change (program 0#64).code.length = 0x5bc
  decide +kernel

theorem logical_code {base : Address} {cpu : Arm64.State} {message : Crypto.Reference.ByteList}
    {extent : Nat} {authority : Authority} (entry : MemoryEntry base cpu message extent authority) :
    (program base).CodeLoaded (logicalState (callMemory base cpu extent) message cpu).mem := by
  let memory := callMemory base cpu extent
  apply codeLoaded_iff.mpr
  refine ⟨entry.codeAligned, ?_, ?_⟩
  · rw [code_length]
    change base.toNat + 0x5bc ≤ 2^64
    have valid := entry.memory.imageValid
    change base.toNat + (0x5c0 + 8 * ROUNDS) ≤ 2^64 at valid
    omega
  · intro i h
    have length := code_length base
    have bound : i < memory.image.bytes := by
      change i < 0x5c0 + 8 * ROUNDS
      omega
    have inside := caller_region_contains_offset memory.image entry.memory.imageValid i bound
    change memory.image.Contains (base + BitVec.ofNat 64 i) at inside
    refine ⟨entry.codeBytes i h, ?_, no_lazy memory message cpu.mem _⟩
    change (logicalMemory memory message cpu.mem).perm _ = _
    rw [logical_perm]
    unfold logicalPermission
    exact if_pos inside

private theorem mapped_call_entry {base : Address} {cpu : Arm64.State} {message : Crypto.Reference.ByteList}
    {extent : Nat} {authority : Authority} (entry : MemoryEntry base cpu message extent authority) (m : Arm64.Memory)
    (input : EncodedByteList m (cpu.readReg64 .x0) message)
    (table : ∀ i : Fin ROUNDS, m.read64 (wordAddress (base + 0x5c0#64) i.val) = RC[i].toBitVec)
    (read : ∀ p, (callMemory base cpu extent).reads message p → m.canRead p 1 = true)
    (write : ∀ p, (callMemory base cpu extent).scope.exclusive p → m.canWrite p 1 = true) :
    let view := cpu.setMem m
    CallEntry base view message ∧
      ∀ i : Fin 32, OutsideFrameWords (frameBase view) (view.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
  let memory := callMemory base cpu extent
  have header (off : Nat) (fit : off + 8 ≤ 16) :
      m.canRead (memory.header.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read m memory.header entry.memory.header_valid (fun _ h => read _ (.inl h))
      off 8 fit
  have image (off : Nat) (fit : off + 8 ≤ memory.image.bytes) :
      m.canRead (base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read m memory.image entry.memory.imageValid (fun _ h => read _ (.inr (.inr (.inr h))))
      off 8 fit
  have stack (i : Nat) (fit : i < 50) : m.canRead (wordAddress (frameBase cpu) i) 8 = true :=
    caller_region_read m memory.frame entry.memory.frameValid
      (fun _ h => read _ (.inr (.inr (.inl h)))) (8 * i) 8 (by change 8 * i + 8 ≤ 400; omega)
  have store (i : Nat) (fit : i < 50) : m.canWrite (wordAddress (frameBase cpu) i) 8 = true :=
    caller_region_write m memory.frame entry.memory.frameValid
      (fun _ h => write _ (.inr h)) (8 * i) 8 (by change 8 * i + 8 ≤ 400; omega)
  have out (i : Nat) (fit : i < 4) : m.canWrite (wordAddress (cpu.readReg64 .x1) i) 8 = true :=
    caller_region_write m memory.digest entry.memory.digestValid
      (fun _ h => write _ (.inl h)) (8 * i) 8 (by change 8 * i + 8 ≤ 32; omega)
  have external (p : Address)
      (inside : memory.input.Contains p ∨ memory.digest.Contains p ∨ memory.image.Contains p) :
      OutsideFrameWords (frameBase cpu) p := by
    have apart := entry.memory.frame_outside inside
    change 400 ≤ (p - frameBase cpu).toNat at apart
    intro n hn j hit
    rw [hit, wordAddress_distance _ (by omega)] at apart
    have := j.isLt
    omega
  refine ⟨⟨entry.pc, entry.running, ?_, entry.memory.countFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, out⟩, ?_⟩
  · exact input
  · simpa [show memory.header.base = cpu.readReg64 .x0 + 8#64 from rfl] using header 0 (by decide)
  · have length := header 8 (by decide)
    change m.canRead (cpu.readReg64 .x0 + 8#64 + 8#64) 8 = true at length
    rw [BitVec.add_assoc] at length
    exact length
  · exact ⟨entry.stackAligned, stack, store⟩
  · intro start n fit
    exact caller_region_read m (memory.payload message) entry.memory.payload_valid
      (fun _ h => read _ (.inr (.inl h))) start n fit
  · intro i fit
    exact external _ (.inl (entry.memory.payload_inside (caller_region_contains_offset _ entry.memory.payload_valid i fit)))
  · intro i
    exact table i
  · intro i
    have readable := image (0x5c0 + 8 * i.val) (by change 0x5c0 + 8 * i.val + 8 ≤ 0x5c0 + 8 * ROUNDS; omega)
    simpa only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc] using readable
  · intro i k
    apply external _ (.inr (.inr ?_))
    rw [wordAddress_byte]
    have address : base + 0x5c0#64 + BitVec.ofNat 64 (8 * i.val + k.val) =
        base + BitVec.ofNat 64 (0x5c0 + (8 * i.val + k.val)) := by
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    apply caller_region_contains_offset _ entry.memory.imageValid
    change 0x5c0 + (8 * i.val + k.val) < 0x5c0 + 8 * ROUNDS
    have := i.isLt
    have := k.isLt
    omega
  · intro i
    exact external _ (.inr (.inl (caller_region_contains_offset _ entry.memory.digestValid i.val i.isLt)))

theorem logical_call_entry {base : Address} {cpu : Arm64.State} {message : Crypto.Reference.ByteList}
    {extent : Nat} {authority : Authority} (entry : MemoryEntry base cpu message extent authority) :
    let view := logicalState (callMemory base cpu extent) message cpu
    CallEntry base view message ∧
      ∀ i : Fin 32, OutsideFrameWords (frameBase view) (view.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
  apply mapped_call_entry entry
  · exact ⟨(logical_read64 _ _ _ _).trans entry.input.size, (logical_read64 _ _ _ _).trans entry.input.offset,
      (logical_read64 _ _ _ _).trans entry.input.count, entry.input.bytes⟩
  · exact fun i => (logical_read64 _ _ _ _).trans (entry.constants i)
  · exact fun _ h => logical_read_one entry.memory h
  · exact fun _ h => logical_write_one entry.memory h

theorem original_call_entry {base : Address} {cpu : Arm64.State} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : MemoryEntry base cpu message extent (machineAuthority cpu.mem)) :
    CallEntry base cpu message ∧
      ∀ i : Fin 32, OutsideFrameWords (frameBase cpu) (cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) :=
  mapped_call_entry entry cpu.mem entry.input entry.constants (fun _ => machine_read entry.memory)
    (fun _ => machine_write entry.memory)


end Crypto.Keccak256.ARM64
