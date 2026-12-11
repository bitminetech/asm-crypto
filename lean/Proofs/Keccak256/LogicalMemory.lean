import Proofs.Keccak256.MemoryContract
import Proofs.HMACSHA256.ARM64Scheduling

namespace Crypto.Keccak256

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

local instance (region : Region) (p : Address) : Decidable (region.Contains p) :=
  inferInstanceAs (Decidable (region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + region.bytes))

/-- Bytewise capability checks are taken from the original machine memory. -/
def machineAuthority (m : Arm64.Memory) : Authority where
  readable p := m.canRead p 1 = true
  writable p := m.canWrite p 1 = true
  executable p := m.canExec p 1 = true

def logicalPermission (memory : CallMemory) (message : Crypto.Reference.ByteList) (p : Address) : Option Arm64.Perm :=
  if memory.image.Contains p then some Arm64.Perm.rx
  else if memory.frame.Contains p then some Arm64.Perm.rw
  else if memory.digest.Contains p then some { r := false, w := true, x := false }
  else if memory.header.Contains p ∨ (memory.payload message).Contains p then some Arm64.Perm.ro
  else none

def logicalMemory (memory : CallMemory) (message : Crypto.Reference.ByteList) (m : Arm64.Memory) : Arm64.Memory :=
  Arm64.Memory.ofFn m.read8 (logicalPermission memory message)

theorem logical_read64 (memory : CallMemory) (message : Crypto.Reference.ByteList)
    (m : Arm64.Memory) (p : Address) :
    (logicalMemory memory message m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, show ∀ q, (logicalMemory memory message m).read8 q = m.read8 q from fun _ => rfl]

theorem no_lazy (memory : CallMemory) (message : Crypto.Reference.ByteList) (m : Arm64.Memory) (p : Address) :
    (logicalMemory memory message m).isLazyFree p = false := by
  by_cases image : memory.image.Contains p <;>
    by_cases frame : memory.frame.Contains p <;>
    by_cases digest : memory.digest.Contains p <;>
    by_cases input : memory.header.Contains p ∨ (memory.payload message).Contains p
  all_goals simp [logicalMemory, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree, logicalPermission,
    image, frame, digest, input, Arm64.Perm.rx, Arm64.Perm.rw, Arm64.Perm.ro]

theorem logical_perm (memory : CallMemory) (message : Crypto.Reference.ByteList) (m : Arm64.Memory)
    (p : Address) : (logicalMemory memory message m).perm p = logicalPermission memory message p := by
  by_cases image : memory.image.Contains p <;>
    by_cases frame : memory.frame.Contains p <;>
    by_cases digest : memory.digest.Contains p <;>
    by_cases input : memory.header.Contains p ∨ (memory.payload message).Contains p
  all_goals simp [logicalMemory, Arm64.Memory.ofFn, Arm64.Memory.perm, logicalPermission,
    image, frame, digest, input, Arm64.Perm.rwx, Arm64.Perm.rx, Arm64.Perm.rw, Arm64.Perm.ro]

theorem read_bound {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory} {p : Address}
    (read : ((logicalMemory memory message m).perm p).r = true) : memory.reads message p := by
  rw [logical_perm] at read
  unfold logicalPermission at read
  split at read
  · exact .inr (.inr (.inr ‹_›))
  split at read
  · exact .inr (.inr (.inl ‹_›))
  split at read
  · contradiction
  split at read
  · rcases ‹memory.header.Contains p ∨ (memory.payload message).Contains p› with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · contradiction

theorem exec_bound {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory} {p : Address}
    (exec : ((logicalMemory memory message m).perm p).x = true) : memory.image.Contains p := by
  rw [logical_perm] at exec
  unfold logicalPermission at exec
  split at exec
  · assumption
  repeat' split at exec
  all_goals contradiction

theorem write_bound {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory} {p : Address}
    (write : (((logicalMemory memory message m).perm p).w && !((logicalMemory memory message m).perm p).x) = true) :
    memory.scope.exclusive p := by
  rw [logical_perm] at write
  unfold logicalPermission at write
  split at write
  · contradiction
  split at write
  · exact .inr ‹_›
  split at write
  · exact .inl ‹_›
  split at write <;> contradiction

theorem machine_read {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory}
    (valid : memory.Valid message (machineAuthority m)) {p : Address} (h : memory.reads message p) :
    m.canRead p 1 = true := by
  rcases h with header | payload | frame | image
  · exact valid.inputRead p (valid.header_inside header)
  · exact valid.inputRead p (valid.payload_inside payload)
  · exact valid.frameRead p frame
  · exact valid.imageRead p image

theorem machine_write {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory}
    (valid : memory.Valid message (machineAuthority m)) {p : Address} (h : memory.scope.exclusive p) :
    m.canWrite p 1 = true :=
  h.elim (valid.digestWrite p) (valid.frameWrite p)

theorem scoped_memory {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory}
    {authority : Authority} (valid : memory.Valid message authority) :
    ScopedPermissions memory.scope (logicalMemory memory message m) :=
  ⟨fun _ h => valid.read_protected (read_bound h), fun _ h => .inl (.inr (exec_bound h)), fun _ h => write_bound h⟩

theorem logical_read_one {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (read : memory.reads message p) : (logicalMemory memory message m).canRead p 1 = true := by
  have noLazy := no_lazy memory message m p
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, noLazy, Bool.not_false,
    Bool.and_true, logical_perm]
  unfold logicalPermission
  split
  · rfl
  split
  · rfl
  next notFrame =>
    split
    next digest =>
      rcases read with header | payload | frame | image
      · exact (valid.digestInput p ⟨digest, valid.header_inside header⟩).elim
      · exact (valid.digestInput p ⟨digest, valid.payload_inside payload⟩).elim
      · exact (notFrame frame).elim
      · contradiction
    next _ =>
      split
      · rfl
      next noInput =>
        rcases read with header | payload | frame | image
        · exact (noInput (.inl header)).elim
        · exact (noInput (.inr payload)).elim
        · exact (notFrame frame).elim
        · contradiction

theorem logical_write_one {memory : CallMemory} {message : Crypto.Reference.ByteList} {m : Arm64.Memory}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (write : memory.scope.exclusive p) : (logicalMemory memory message m).canWrite p 1 = true := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, logical_perm]
  have notImage : ¬memory.image.Contains p := by
    intro image
    rcases write with digest | frame
    · exact valid.digestImage p ⟨digest, image⟩
    · exact valid.frameImage p ⟨frame, image⟩
  unfold logicalPermission
  rw [if_neg notImage]
  split
  · rfl
  next notFrame =>
    rcases write with digest | frame
    · rw [if_pos digest]; rfl
    · exact (notFrame frame).elim

end Crypto.Keccak256
