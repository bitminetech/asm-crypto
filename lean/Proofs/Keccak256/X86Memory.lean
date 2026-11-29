import Proofs.Keccak256.X86CallGrants
import Proofs.Keccak256.X86Scheduling
import Proofs.Keccak256.MemoryContract

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

def callMemory (base : Val) (s : Cpu) (extent : Nat) : CallMemory where
  input := ⟨s.regs.get .rdi, extent⟩
  digest := ⟨s.regs.get .rsi, 32⟩
  frame := ⟨frameBase s, 496⟩
  image := ⟨base, 0x700 + 8 * ROUNDS⟩

def codeRegion (base : Val) : Region := ⟨base, 0x700⟩

structure MemoryEntry (base : Val) (s : Cpu) (message : Crypto.Reference.ByteList) (extent : Nat)
    (authority : Authority) : Prop where
  memory : (callMemory base s extent).Valid message authority
  executable : ∀ p, (codeRegion base).Contains p → authority.executable p
  canonical : ∀ p, (callMemory base s extent).scope.protected p → X86.canonical p = true
  code : loaded base s
  constants : ∀ i : Fin ROUNDS, s.mem.readSize .q (wordAddress (base + 0x700#64) i.val) = RC[i].toBitVec
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  stackCapacity : 488 ≤ (s.regs.get .rsp).toNat
  input : EncodedByteList (byteView s.mem) (s.regs.get .rdi) message
  pc : s.rip = base
  live : s.ms = none
  direction : s.flags.df = false
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

def logicalAuthority (base : Val) (memory : CallMemory) (message : Crypto.Reference.ByteList) : Authority where
  readable := memory.reads message
  writable := memory.scope.exclusive
  executable := (codeRegion base).Contains

private theorem code_in_image (base : Val) (s : Cpu) (extent : Nat) {p : Val} (within : (codeRegion base).Contains p) :
    (callMemory base s extent).image.Contains p := by
  obtain ⟨lo, hi⟩ := within
  change p.toNat < base.toNat + 0x700 at hi
  exact ⟨lo, by change p.toNat < base.toNat + (0x700 + 8 * ROUNDS); omega⟩

theorem logical_scoped {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) :
    ScopedAuthority (callMemory base s extent).scope (logicalAuthority base (callMemory base s extent) message) :=
  ⟨fun _ read => entry.memory.read_protected read, fun _ h => h,
    fun _ exec => .inl (.inr (code_in_image base s extent exec))⟩

private theorem code_valid {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) : (codeRegion base).Valid := by
  have fits := entry.memory.imageValid
  change base.toNat + (0x700 + 8 * ROUNDS) ≤ 2^64 at fits
  change base.toNat + 0x700 ≤ 2^64
  omega

private theorem code_pointer {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) (off : Nat) (within : off < 0x700) :
    X86.canonical (base + BitVec.ofNat 64 off) = true :=
  entry.canonical _ (.inl (.inr (code_in_image base s extent
    (caller_region_contains_offset _ (code_valid entry) off within))))

private theorem table_byte (base : Val) (i : Fin ROUNDS) (k : Fin 8) :
    wordAddress (base + 0x700#64) i.val + BitVec.ofNat 64 k.val =
      base + BitVec.ofNat 64 (0x700 + (8 * i.val + k.val)) := by
  simp only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem logical_call_entry {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) : CallEntry base s message := by
  let memory := callMemory base s extent
  refine ⟨entry.pc, entry.live, entry.direction, entry.input, entry.memory.countFits, ?_, ?_, entry.constants, ?_,
    code_pointer entry 189 (by decide), code_pointer entry 191 (by decide),
    code_pointer entry 77 (by decide), code_pointer entry 245 (by decide)⟩
  · intro i
    have header := entry.memory.layout.1
    have capacity : message.offset + message.bytes.size ≤ extent := entry.memory.usedExtent
    have byte := caller_region_contains_offset memory.input entry.memory.inputValid i.val (by change i.val < extent; omega)
    exact Nat.le_trans (by decide : 488 ≤ 496) (entry.memory.frame_outside (.inl byte))
  · intro i fit
    have byte := entry.memory.payload_inside (caller_region_contains_offset _ entry.memory.payload_valid i fit)
    exact Nat.le_trans (by decide : 488 ≤ 496) (entry.memory.frame_outside (.inl byte))
  · intro i j
    apply Nat.le_trans (by decide : 488 ≤ 496)
    apply entry.memory.frame_outside
    refine .inr (.inr ?_)
    change memory.image.Contains (wordAddress (base + 0x700#64) i.val + BitVec.ofNat 64 j.val)
    rw [table_byte]
    apply caller_region_contains_offset memory.image entry.memory.imageValid
    change 0x700 + (8 * i.val + j.val) < 0x700 + 8 * ROUNDS
    have := i.isLt
    have := j.isLt
    omega

set_option maxRecDepth 32768 in
private theorem image_length : byteLength instructions = 0x700 := by decide +kernel

theorem image_grants {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) :
    ImageGrants (logicalAuthority base (callMemory base s extent) message) base := by
  intro off within
  rw [image_length] at within
  have point := caller_region_contains_offset _ (code_valid entry) off within
  have image := code_in_image base s extent point
  refine ⟨code_pointer entry off within, point, ?_⟩
  rintro (digest | frame)
  · exact entry.memory.digestImage _ ⟨digest, image⟩
  · exact entry.memory.frameImage _ ⟨frame, image⟩

theorem digest_apart {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) :
    ∀ i < 496, 32 ≤ (frameBase s + BitVec.ofNat 64 i - s.regs.get .rsi).toNat := by
  intro i fit
  let memory := callMemory base s extent
  have inFrame := caller_region_contains_offset memory.frame entry.memory.frameValid i fit
  apply caller_outside_delta memory.digest entry.memory.digestValid
  intro inDigest
  exact entry.memory.digestFrame _ ⟨inDigest, inFrame⟩

private theorem slice_grant {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) (region : Region)
    (valid : region.Valid) (write : Bool) {off n : Nat} (within : off + n ≤ region.bytes)
    (permitted : ∀ p, region.Contains p → if write then (callMemory base s extent).scope.exclusive p
      else (callMemory base s extent).reads message p) :
    AllowedData (logicalAuthority base (callMemory base s extent) message)
      ⟨write, region.base + BitVec.ofNat 64 off, n⟩ := by
  rintro p ⟨j, inside, rfl⟩
  change j < n at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have byte := caller_region_contains_offset region valid (off + j) (by omega)
  have access := permitted _ byte
  cases write
  · exact ⟨entry.canonical _ (entry.memory.read_protected access), access⟩
  · exact ⟨entry.canonical _ (.inr access), access⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem logical_grants {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base s message extent authority) {code : List Instr}
    (identified : roundCode = some code) :
    DataGranted (logicalAuthority base (callMemory base s extent) message) (callCode code message.bytes) s := by
  let memory := callMemory base s extent
  let rights := logicalAuthority base memory message
  have header (off : Nat) (fits : off + 8 ≤ 16) :
      AllowedData rights ⟨false, memory.header.base + BitVec.ofNat 64 off, 8⟩ :=
    slice_grant entry memory.header entry.memory.header_valid false fits (fun _ h => .inl h)
  have payloadRead (off n : Nat) (fits : off + n ≤ message.bytes.size) :
      AllowedData rights ⟨false, (memory.payload message).base + BitVec.ofNat 64 off, n⟩ :=
    slice_grant entry (memory.payload message) entry.memory.payload_valid false fits (fun _ h => .inr (.inl h))
  have frameRead (off n : Nat) (fits : off + n ≤ 496) :
      AllowedData rights ⟨false, memory.frame.base + BitVec.ofNat 64 off, n⟩ :=
    slice_grant entry memory.frame entry.memory.frameValid false fits (fun _ h => .inr (.inr (.inl h)))
  have frameWrite (off n : Nat) (fits : off + n ≤ 496) :
      AllowedData rights ⟨true, memory.frame.base + BitVec.ofNat 64 off, n⟩ :=
    slice_grant entry memory.frame entry.memory.frameValid true fits (fun _ h => .inr h)
  have scratch (off : Nat) : frameBase s + 200#64 + BitVec.ofNat 64 off =
      memory.frame.base + BitVec.ofNat 64 (200 + off) := by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have scratchRead : ReadBytes rights (frameBase s + 200#64) 136 := by
    intro i fit
    change AllowedData rights ⟨false, frameBase s + 200#64 + BitVec.ofNat 64 i, 1⟩
    rw [scratch]
    exact frameRead (200 + i) 1 (by omega)
  have scratchWrite : WriteBytes rights (frameBase s + 200#64) 136 := by
    intro i fit
    change AllowedData rights ⟨true, frameBase s + 200#64 + BitVec.ofNat 64 i, 1⟩
    rw [scratch]
    exact frameWrite (200 + i) 1 (by omega)
  have scratchWords : ReadWords rights (frameBase s + 200#64) 17 := by
    intro i fit
    unfold wordAddress
    rw [scratch]
    exact frameRead (200 + 8 * i) 8 (by omega)
  have scratchZero : WriteWords rights (frameBase s + 200#64) 17 := by
    intro i fit
    unfold wordAddress
    rw [scratch]
    exact frameWrite (200 + 8 * i) 8 (by omega)
  have constants : ReadWords rights (base + 0x700#64) ROUNDS := by
    intro i fit
    have address : wordAddress (base + 0x700#64) i = base + BitVec.ofNat 64 (0x700 + 8 * i) := by
      simp only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    exact slice_grant entry memory.image entry.memory.imageValid false
      (by change 0x700 + 8 * i + 8 ≤ 0x700 + 8 * ROUNDS; omega) (fun _ h => .inr (.inr (.inr h)))
  have digest : WriteWords rights (s.regs.get .rsi) 4 := by
    intro i fit
    exact slice_grant entry memory.digest entry.memory.digestValid true
      (by change 8 * i + 8 ≤ 32; omega) (fun _ h => .inl h)
  have offset : AllowedData rights ⟨false, s.regs.get .rdi + 8#64, 8⟩ := by
    have h := header 0 (by decide)
    change AllowedData rights ⟨false, s.regs.get .rdi + 8#64 + 0#64, 8⟩ at h
    rwa [BitVec.add_zero] at h
  have count : AllowedData rights ⟨false, s.regs.get .rdi + 16#64, 8⟩ := by
    have h := header 8 (by decide)
    change AllowedData rights ⟨false, s.regs.get .rdi + 8#64 + 8#64, 8⟩ at h
    rw [BitVec.add_assoc] at h
    exact h
  exact call_granted identified rights s message (logical_call_entry entry) offset count
    (fun i fit => payloadRead (8*i) 8 (by omega)) (fun i fit => payloadRead i 1 (by omega))
    (fun i fit => frameRead (8*i) 8 (by omega)) (fun i fit => frameWrite (8*i) 8 (by omega))
    scratchRead scratchWrite scratchWords scratchZero constants digest (digest_apart entry)

end Crypto.Keccak256.X86_64
