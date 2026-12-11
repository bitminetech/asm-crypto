import Proofs.Keccak256.RISCV64CallGrants
import Proofs.Keccak256.LogicalMemory

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Access CPU)
open Crypto.Baseline
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

def callMemory (base : Addr) (cpu : CPU) (extent : Nat) : CallMemory where
  input := ⟨cpu.reg 10#5, extent⟩
  digest := ⟨cpu.reg 11#5, 32⟩
  frame := ⟨frameBase cpu, 432⟩
  image := ⟨base, 0x560 + 8 * ROUNDS⟩

structure MemoryEntry (base : Addr) (cpu : CPU) (message : Crypto.Reference.ByteList)
    (extent : Nat) (authority : Authority) : Prop where
  memory : (callMemory base cpu extent).Valid message authority
  codeExec : ∀ i < codeBytes, authority.executable (base + BitVec.ofNat 64 i)
  codeAligned : base.toNat % 8 = 0
  code : loaded base cpu
  constants : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x560#64) i.val) = RC[i].toBitVec
  stackAligned : (frameBase cpu).toNat % 16 = 0
  stackCapacity : 432 ≤ (cpu.reg 2#5).toNat
  input : EncodedByteList cpu.mem (cpu.reg 10#5) message
  pc : cpu.pc = base
  linkAligned : (cpu.reg 1#5).toNat % 2 = 0

def logicalState (memory : CallMemory) (message : Crypto.Reference.ByteList) (cpu : CPU) : CPU :=
  { cpu with mem := logicalMemory memory message cpu.mem }

private theorem table_byte (base : Addr) (i : Fin ROUNDS) (k : Fin 8) :
    wordAddress (base + 0x560#64) i.val + BitVec.ofNat 64 k.val =
      base + BitVec.ofNat 64 (0x560 + (8 * i.val + k.val)) := by
  simp only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem logical_call_entry {base : Addr} {cpu : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base cpu message extent authority) :
    CallEntry base (logicalState (callMemory base cpu extent) message cpu) message := by
  let memory := callMemory base cpu extent
  refine ⟨entry.pc, ?_, entry.memory.countFits, ?_, ?_, ?_, ?_⟩
  · exact ⟨(logical_read64 _ _ _ _).trans entry.input.size, (logical_read64 _ _ _ _).trans entry.input.offset,
      (logical_read64 _ _ _ _).trans entry.input.count, entry.input.bytes⟩
  · intro i
    have start := entry.memory.layout.1
    have used : message.offset + message.bytes.size ≤ extent := entry.memory.usedExtent
    exact entry.memory.frame_outside (.inl
      (caller_region_contains_offset memory.input entry.memory.inputValid i.val (by
        change i.val < extent
        omega)))
  · intro i within
    exact entry.memory.frame_outside (.inl (entry.memory.payload_inside
      (caller_region_contains_offset _ entry.memory.payload_valid i within)))
  · intro i
    exact (logical_read64 _ _ _ _).trans (entry.constants i)
  · intro i k
    apply entry.memory.frame_outside
    refine .inr (.inr ?_)
    change memory.image.Contains (wordAddress (base + 0x560#64) i.val + BitVec.ofNat 64 k.val)
    rw [table_byte]
    apply caller_region_contains_offset memory.image entry.memory.imageValid
    change 0x560 + (8 * i.val + k.val) < 0x560 + 8 * ROUNDS
    have := k.isLt
    have := i.isLt
    omega

set_option maxRecDepth 32768 in
private theorem image_extent : byteLength instructions = codeBytes := by
  decide +kernel

private theorem logical_rx {base : Addr} {cpu : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base cpu message extent authority) {i : Nat} (within : i < codeBytes) :
    ((logicalState (callMemory base cpu extent) message cpu).mem.perm (base + BitVec.ofNat 64 i)) = some Arm64.Perm.rx := by
  have image := caller_region_contains_offset (callMemory base cpu extent).image entry.memory.imageValid i
    (by change i < 0x560 + 8 * ROUNDS; change i < 0x55a at within; omega)
  change (callMemory base cpu extent).image.Contains (base + BitVec.ofNat 64 i) at image
  unfold logicalState
  rw [logical_perm]
  unfold logicalPermission
  exact if_pos image

theorem logical_image {base : Addr} {cpu : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base cpu message extent authority) :
    let view := logicalState (callMemory base cpu extent) message cpu
    loaded base view ∧ ImageReadOnly base view ∧ view.mem.canExec base codeBytes = true := by
  refine ⟨entry.code, ?_, ?_⟩
  · intro j within
    rw [image_extent] at within
    rw [logical_rx entry within]
    rfl
  · apply (allPerm_true_iff _ (·.x) base codeBytes).mpr
    intro i within
    rw [logical_rx entry within]
    rfl

private theorem aligned_add (base : Addr) (off : Nat) (baseAligned : base.toNat % 8 = 0)
    (offAligned : off % 8 = 0) : (base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem double_read {cpu : CPU} {p : Addr} (aligned : p.toNat % 8 = 0) (grant : cpu.mem.canRead p 8 = true) :
    allowed cpu (.read p .double) = true := by
  simp [allowed, Access.permitted, Crypto.RISCV64.Width.bytes, aligned, grant]

private theorem double_write {cpu : CPU} {p : Addr} (aligned : p.toNat % 8 = 0) (grant : cpu.mem.canWrite p 8 = true) :
    allowed cpu (.write p .double) = true := by
  simp [allowed, Access.permitted, Crypto.RISCV64.Width.bytes, aligned, grant]

private theorem byte_read {cpu : CPU} {p : Addr} (grant : cpu.mem.canRead p 1 = true) :
    allowed cpu (.read p .byte) = true := by
  simp only [allowed, Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true,
    Bool.true_and, grant]

private theorem byte_write {cpu : CPU} {p : Addr} (grant : cpu.mem.canWrite p 1 = true) :
    allowed cpu (.write p .byte) = true := by
  simp only [allowed, Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true,
    Bool.true_and, grant]

set_option maxRecDepth 8192 in
private theorem mapped_grants {base : Addr} {cpu : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base cpu message extent authority) {code : List Op}
    (identified : roundCode = some code) (m : Arm64.Memory)
    (call : CallEntry base {cpu with mem := m} message)
    (read : ∀ p, (callMemory base cpu extent).reads message p → m.canRead p 1 = true)
    (write : ∀ p, (callMemory base cpu extent).scope.exclusive p → m.canWrite p 1 = true)
    (exec : m.canExec base codeBytes = true) :
    let view := {cpu with mem := m}
    (observations (callCode code message.bytes) view).all (allowed view) = true := by
  let memory := callMemory base cpu extent
  let view := {cpu with mem := m}
  have mapped_read (region : Region) (valid : region.Valid)
      (inside : ∀ p, region.Contains p → memory.reads message p)
      {off count : Nat} (fit : off + count ≤ region.bytes) :
      m.canRead (region.base + BitVec.ofNat 64 off) count = true :=
    caller_region_read m region valid (fun p h => read p (inside p h)) off count fit
  have mapped_write (region : Region) (valid : region.Valid)
      (inside : ∀ p, region.Contains p → memory.scope.exclusive p)
      {off count : Nat} (fit : off + count ≤ region.bytes) :
      m.canWrite (region.base + BitVec.ofNat 64 off) count = true :=
    caller_region_write m region valid (fun p h => write p (inside p h)) off count fit
  have headerAligned : memory.header.base.toNat % 8 = 0 :=
    aligned_add memory.input.base 8 entry.memory.inputAligned (by decide)
  have headerRead (off : Nat) (fit : off + 8 ≤ 16) (aligned : off % 8 = 0) :
      allowed view (.read (memory.header.base + BitVec.ofNat 64 off) .double) = true :=
    double_read (aligned_add _ _ headerAligned aligned)
      (mapped_read memory.header entry.memory.header_valid (fun _ h => .inl h) fit)
  have payloadAligned : (memory.payload message).base.toNat % 8 = 0 :=
    aligned_add memory.input.base message.offset entry.memory.inputAligned entry.memory.layout.2.1
  have payloadRead : ReadWords view (payloadStart view message) (message.bytes.size / 8) := by
    intro i fit
    apply double_read (aligned_add _ _ payloadAligned (by omega : 8 * i % 8 = 0))
    exact mapped_read (memory.payload message) entry.memory.payload_valid
      (fun _ h => .inr (.inl h)) (by change 8 * i + 8 ≤ message.bytes.size; omega)
  have byteRead : ReadBytes view (payloadStart view message) message.bytes.size := by
    intro i fit
    have grant := mapped_read (memory.payload message) entry.memory.payload_valid
      (fun _ h => .inr (.inl h)) (by change i + 1 ≤ message.bytes.size; omega : i + 1 ≤ (memory.payload message).bytes)
    change allowed view (.read ((memory.payload message).base + BitVec.ofNat 64 i) .byte) = true
    exact byte_read grant
  have frameAligned : memory.frame.base.toNat % 8 = 0 := by
    have a := entry.stackAligned
    change (frameBase cpu).toNat % 8 = 0
    omega
  have frameRead (off n : Nat) (fit : off + n ≤ 432) :
      view.mem.canRead (memory.frame.base + BitVec.ofNat 64 off) n = true :=
    mapped_read memory.frame entry.memory.frameValid (fun _ h => .inr (.inr (.inl h))) fit
  have frameWrite (off n : Nat) (fit : off + n ≤ 432) :
      view.mem.canWrite (memory.frame.base + BitVec.ofNat 64 off) n = true :=
    mapped_write memory.frame entry.memory.frameValid (fun _ h => .inr h) fit
  have readWords : ReadWords view (frameBase view) 54 := by
    intro i fit
    exact double_read (aligned_add _ _ frameAligned (by omega : 8 * i % 8 = 0)) (frameRead (8 * i) 8 (by omega))
  have writeWords : WriteWords view (frameBase view) 54 := by
    intro i fit
    exact double_write (aligned_add _ _ frameAligned (by omega : 8 * i % 8 = 0)) (frameWrite (8 * i) 8 (by omega))
  have scratchAddress (off : Nat) : frameBase view + 200#64 + BitVec.ofNat 64 off =
      memory.frame.base + BitVec.ofNat 64 (200 + off) := by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have scratchReads : ReadBytes view (frameBase view + 200#64) 136 := by
    intro i fit
    change allowed view (.read (frameBase view + 200#64 + BitVec.ofNat 64 i) .byte) = true
    rw [scratchAddress]
    exact byte_read (frameRead (200 + i) 1 (by omega))
  have scratchWrites : WriteBytes view (frameBase view + 200#64) 136 := by
    intro i fit
    change allowed view (.write (frameBase view + 200#64 + BitVec.ofNat 64 i) .byte) = true
    rw [scratchAddress]
    exact byte_write (frameWrite (200 + i) 1 (by omega))
  have scratchWords : ReadWords view (frameBase view + 200#64) 17 := by
    intro i fit
    unfold wordAddress
    rw [scratchAddress]
    exact double_read (aligned_add _ _ frameAligned (by omega : (200 + 8 * i) % 8 = 0))
      (frameRead (200 + 8 * i) 8 (by omega))
  have scratchZero : WriteWords view (frameBase view + 200#64) 17 := by
    intro i fit
    unfold wordAddress
    rw [scratchAddress]
    exact double_write (aligned_add _ _ frameAligned (by omega : (200 + 8 * i) % 8 = 0))
      (frameWrite (200 + 8 * i) 8 (by omega))
  have constants : ReadWords view (base + 0x560#64) ROUNDS := by
    intro i fit
    have atWord : wordAddress (base + 0x560#64) i = base + BitVec.ofNat 64 (0x560 + 8 * i) := by
      simp only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]
    rw [atWord]
    exact double_read (aligned_add _ _ entry.codeAligned (by omega : (0x560 + 8 * i) % 8 = 0))
      (mapped_read memory.image entry.memory.imageValid (fun _ h => .inr (.inr (.inr h)))
        (by change 0x560 + 8 * i + 8 ≤ 0x560 + 8 * ROUNDS; omega))
  have digest : WriteWords view (view.reg 11#5) 4 := by
    intro i fit
    exact double_write (aligned_add _ _ entry.memory.digestAligned (by omega : 8 * i % 8 = 0))
      (mapped_write memory.digest entry.memory.digestValid (fun _ h => .inl h)
        (by change 8 * i + 8 ≤ 32; omega))
  have off : allowed view (.read (view.reg 10#5 + 8#64) .double) = true := by
    have h := headerRead 0 (by decide) (by decide)
    change allowed view (.read (view.reg 10#5 + 8#64 + 0#64) .double) = true at h
    rwa [BitVec.add_zero] at h
  have count : allowed view (.read (view.reg 10#5 + 16#64) .double) = true := by
    have h := headerRead 8 (by decide) (by decide)
    change allowed view (.read (view.reg 10#5 + 8#64 + 8#64) .double) = true at h
    rw [BitVec.add_assoc] at h
    exact h
  exact decoded_call_granted identified view message call off count payloadRead byteRead
    readWords writeWords scratchReads scratchWrites scratchWords scratchZero constants digest
    (by have := entry.codeAligned; omega) exec

theorem original_call_entry {base : Addr} {cpu : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base cpu message extent authority) :
    CallEntry base cpu message := by
  have clipped :=  logical_call_entry entry
  exact ⟨entry.pc, entry.input, clipped.fits, clipped.header, clipped.payload, entry.constants, clipped.tableOutside⟩

theorem logical_grants {base : Addr} {cpu : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    {authority : Authority} (entry : MemoryEntry base cpu message extent authority) {code : List Op}
    (identified : roundCode = some code) :
    let view := logicalState (callMemory base cpu extent) message cpu
    (observations (callCode code message.bytes) view).all (allowed view) = true :=
  mapped_grants entry identified _ (logical_call_entry entry)
    (fun _ h => logical_read_one entry.memory h) (fun _ h => logical_write_one entry.memory h)
    (logical_image entry).2.2

theorem original_grants {base : Addr} {cpu : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : MemoryEntry base cpu message extent (machineAuthority cpu.mem)) {code : List Op}
    (identified : roundCode = some code) (exec : cpu.mem.canExec base codeBytes = true) :
    (observations (callCode code message.bytes) cpu).all (allowed cpu) = true := by
  exact mapped_grants entry identified cpu.mem (original_call_entry entry)
    (fun _ => machine_read entry.memory) (fun _ => machine_write entry.memory) exec

end Crypto.Keccak256.RISCV64
