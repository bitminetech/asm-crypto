import Proofs.AES128GHASH.RISCV64.Serial

namespace AES128GHASH.RV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Memory Access Width)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion_aligned stackRegion_valid)

theorem read_from_bytes (m : Memory) (p : Addr) (n : Nat)
    (each : ∀ i < n, m.canRead (p + BitVec.ofNat 64 i) 1 = true) : m.canRead p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h0 : m.canRead (p + 0#64) 1 = true := each 0 (by omega)
    rw [BitVec.add_zero] at h0
    have tail : m.canRead (p + 1#64) n = true := by
      apply ih
      intro i fit
      change m.canRead (p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) 1 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact each (1 + i) (by omega)
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true] at h0
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at tail
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    exact ⟨⟨h0.1, tail.1⟩, ⟨h0.2, tail.2⟩⟩

theorem write_from_bytes (m : Memory) (p : Addr) (n : Nat)
    (each : ∀ i < n, m.canWrite (p + BitVec.ofNat 64 i) 1 = true) : m.canWrite p n = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i fit
  have single := (allPerm_true_iff _ _ _ _).mp (each i fit) 0 (by decide)
  change (fun p : Option Arm64.Perm => p.w && !p.x) (m.perm (p + BitVec.ofNat 64 i + 0#64)) = true at single
  rwa [BitVec.add_zero] at single

theorem read_byte_grant (m : Memory) (p : Addr) (allowed : m.canRead p 1 = true) :
    (Access.read p .byte).permitted m = true := by
  simp [Access.permitted, Width.bytes, allowed, Nat.mod_one]

theorem write_byte_grant (m : Memory) (p : Addr) (allowed : m.canWrite p 1 = true) :
    (Access.write p .byte).permitted m = true := by
  simp [Access.permitted, Width.bytes, allowed, Nat.mod_one]

private theorem stack_slice {base : Addr} (call : SerialInvocation base) (offset i : Nat)
    (inside : offset + i < 32) :
    (frameRegion call.cpu).Contains (stackFloor call.cpu + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _
    (stackRegion_valid _ _ call.stackAvailable) _ inside

private theorem stack_floor_aligned {base : Addr} (call : SerialInvocation base) :
    (stackFloor call.cpu).toNat % 16 = 0 :=
  stackRegion_aligned _ 32 call.stackAligned (by decide) call.stackAvailable

theorem stack_double_alignment {base : Addr} (call : SerialInvocation base) (offset : Nat)
    (aligned : offset % 8 = 0) :
    (stackFloor call.cpu + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have floor := stack_floor_aligned call
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem SerialInvocation.stack_write_double {base : Addr} (call : SerialInvocation base) (offset : Nat)
    (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 32) :
    (Access.write (stackFloor call.cpu + BitVec.ofNat 64 offset) .double).permitted call.cpu.mem = true := by
  have ok := stack_double_alignment call offset aligned
  have write : call.cpu.mem.canWrite (stackFloor call.cpu + BitVec.ofNat 64 offset) 8 = true :=
    write_from_bytes _ _ _ (fun i bound => call.stackWrite _ (stack_slice call offset i (by omega)))
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr ok, write⟩

theorem SerialInvocation.stack_read_double {base : Addr} (call : SerialInvocation base) (offset : Nat)
    (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 32) :
    (Access.read (stackFloor call.cpu + BitVec.ofNat 64 offset) .double).permitted call.cpu.mem = true := by
  have ok := stack_double_alignment call offset aligned
  have read : call.cpu.mem.canRead (stackFloor call.cpu + BitVec.ofNat 64 offset) 8 = true :=
    read_from_bytes _ _ _ (fun i bound => call.stackRead _ (stack_slice call offset i (by omega)))
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr ok, read⟩

theorem Invocation.stack_write_double {base : Addr} (call : Invocation base) (offset : Nat)
    (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 32) :
    (Access.write (stackFloor call.cpu + BitVec.ofNat 64 offset) .double).permitted call.cpu.mem = true :=
  call.serial.stack_write_double offset aligned fits

theorem Invocation.stack_read_double {base : Addr} (call : Invocation base) (offset : Nat)
    (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 32) :
    (Access.read (stackFloor call.cpu + BitVec.ofNat 64 offset) .double).permitted call.cpu.mem = true :=
  call.serial.stack_read_double offset aligned fits

#print axioms SerialInvocation.stack_write_double
end AES128GHASH.RV64
