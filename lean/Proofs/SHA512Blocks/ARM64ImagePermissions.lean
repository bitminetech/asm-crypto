import Proofs.Keccak256.LogicalMemory
import Proofs.ARM64.ImportedFetchBinding

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Baseline
open Crypto.Keccak256 (CallMemory logicalMemory logicalPermission)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference (ByteList)

local instance (region : Region) (p : Address) : Decidable (region.Contains p) :=
  inferInstanceAs (Decidable (region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + region.bytes))

def literalPool (base : Address) : Region := ⟨base + 1640#64, 712⟩

def replayPermission (memory : CallMemory) (message : ByteList) (m : Arm64.Memory) (p : Address) :
    Option Arm64.Perm :=
  if memory.image.Contains p then
    if m.canRead p 1 = true then
      if m.perm p = some Arm64.Perm.rx then some Arm64.Perm.rx else some Arm64.Perm.ro
    else none
  else logicalPermission memory message p

def restrictedImage (memory : CallMemory) (message : ByteList) (m : Arm64.Memory) : Arm64.Memory :=
  Arm64.Memory.ofFn m.read8 (replayPermission memory message m)

theorem restrictedImage_read (memory : CallMemory) (message : ByteList) (m : Arm64.Memory) (p : Address) :
    (restrictedImage memory message m).read8 p = m.read8 p := rfl

private theorem replayPermission_real (memory : CallMemory) (message : ByteList) (m : Arm64.Memory)
    (p : Address) : replayPermission memory message m p = none ∨
      replayPermission memory message m p = some Arm64.Perm.rx ∨
      replayPermission memory message m p = some Arm64.Perm.ro ∨
      replayPermission memory message m p = some Arm64.Perm.rw ∨
      replayPermission memory message m p = some { r := false, w := true, x := false } := by
  unfold replayPermission
  split
  · split
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    · exact .inl rfl
  · unfold logicalPermission
    split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inr (.inr (.inl rfl)))
      · split
        · exact .inr (.inr (.inr (.inr rfl)))
        · split
          · exact .inr (.inr (.inl rfl))
          · exact .inl rfl

private theorem restrictedImage_perm (memory : CallMemory) (message : ByteList) (m : Arm64.Memory) (p : Address) :
    (restrictedImage memory message m).perm p = replayPermission memory message m p := by
  rcases replayPermission_real memory message m p with h | h | h | h | h <;>
    simp only [restrictedImage, Arm64.Memory.ofFn, Arm64.Memory.perm, h] <;> rfl

theorem restrictedImage_noLazy (memory : CallMemory) (message : ByteList) (m : Arm64.Memory) (p : Address) :
    (restrictedImage memory message m).isLazyFree p = false := by
  rcases replayPermission_real memory message m p with h | h | h | h | h <;>
    simp only [restrictedImage, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree, h] <;> rfl

theorem restrictedImage_read64 (memory : CallMemory) (message : ByteList) (m : Arm64.Memory) (p : Address) :
    (restrictedImage memory message m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, restrictedImage_read]

theorem restrictedImage_outsidePerm {memory : CallMemory} {message : ByteList} {m : Arm64.Memory}
    {p : Address} (outside : ¬memory.image.Contains p) :
    (restrictedImage memory message m).perm p = (logicalMemory memory message m).perm p := by
  rw [restrictedImage_perm, Crypto.Keccak256.logical_perm, replayPermission, if_neg outside]

theorem restrictedImage_rx {memory : CallMemory} {message : ByteList} {m : Arm64.Memory} {p : Address}
    (inside : memory.image.Contains p) (exec : m.perm p = some Arm64.Perm.rx) (stable : m.isLazyFree p = false) :
    (restrictedImage memory message m).perm p = some Arm64.Perm.rx := by
  have readable : m.canRead p 1 = true := by
    simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, exec, stable, Arm64.Perm.rx]
  rw [restrictedImage_perm]
  simp [replayPermission, inside, exec, readable]

theorem restrictedImage_execute {memory : CallMemory} {message : ByteList} {m : Arm64.Memory} {p : Address}
    (allowed : ((restrictedImage memory message m).perm p).x = true) : (m.perm p).x = true := by
  by_cases image : memory.image.Contains p
  · rw [restrictedImage_perm] at allowed
    by_cases read : m.canRead p 1 = true
    · by_cases exec : m.perm p = some Arm64.Perm.rx
      · rw [exec]
        rfl
      · simp [replayPermission, image, exec, read, Arm64.Perm.ro] at allowed
    · simp [replayPermission, image, read] at allowed
  · rw [restrictedImage_outsidePerm image] at allowed
    exact (image (Crypto.Keccak256.exec_bound allowed)).elim

theorem restrictedImage_imageRead {memory : CallMemory} {message : ByteList} {m : Arm64.Memory} {p : Address}
    (inside : memory.image.Contains p) (granted : m.canRead p 1 = true) :
    (restrictedImage memory message m).canRead p 1 = true := by
  have yes : ((restrictedImage memory message m).perm p).r = true := by
    rw [restrictedImage_perm, replayPermission, if_pos inside, if_pos granted]
    split <;> rfl
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, restrictedImage_noLazy,
    Bool.not_false, Bool.and_true, yes]

theorem restrictedImage_imageRead_refines {memory : CallMemory} {message : ByteList} {m : Arm64.Memory} {p : Address}
    (inside : memory.image.Contains p)
    (read : ((restrictedImage memory message m).perm p).r = true) : m.canRead p 1 = true := by
  rw [restrictedImage_perm, replayPermission, if_pos inside] at read
  split at read
  · assumption
  · contradiction

theorem restrictedImage_readOne {memory : CallMemory} {message : ByteList} {m : Arm64.Memory}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (read : memory.reads message p) (imageRead : memory.image.Contains p → m.canRead p 1 = true) :
    (restrictedImage memory message m).canRead p 1 = true := by
  by_cases inImage : memory.image.Contains p
  · exact restrictedImage_imageRead inImage (imageRead inImage)
  · have prev := Crypto.Keccak256.logical_read_one (m := m) valid read
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      restrictedImage_noLazy, Crypto.Keccak256.no_lazy, Bool.not_false, Bool.and_true] at prev ⊢
    simpa only [restrictedImage_outsidePerm inImage] using prev

theorem restrictedImage_writeOne {memory : CallMemory} {message : ByteList} {m : Arm64.Memory}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (allowed : memory.scope.exclusive p) : (restrictedImage memory message m).canWrite p 1 = true := by
  have outside (image : memory.image.Contains p) : False := by
    rcases allowed with digest | frame
    · exact valid.digestImage p ⟨digest, image⟩
    · exact valid.frameImage p ⟨frame, image⟩
  have prev := Crypto.Keccak256.logical_write_one (m := m) valid allowed
  simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, restrictedImage_outsidePerm outside] using prev

theorem restrictedImage_scoped {memory : CallMemory} {message : ByteList} {m : Arm64.Memory}
    {authority : Authority} (valid : memory.Valid message authority) :
    ScopedPermissions memory.scope (restrictedImage memory message m) := by
  have old := Crypto.Keccak256.scoped_memory (m := m) valid
  refine ⟨?_, ?_, ?_⟩
  · intro p read
    by_cases image : memory.image.Contains p
    · exact .inl (.inr image)
    · exact old.read p (by simpa only [restrictedImage_outsidePerm image] using read)
  · intro p execute
    by_cases image : memory.image.Contains p
    · exact .inl (.inr image)
    · exact old.execute p (by simpa only [restrictedImage_outsidePerm image] using execute)
  · intro p write
    by_cases image : memory.image.Contains p
    · rw [restrictedImage_perm, replayPermission, if_pos image] at write
      split at write
      · split at write <;> contradiction
      · contradiction
    · exact old.write p (by simpa only [restrictedImage_outsidePerm image] using write)

end Crypto.SHA512Blocks.ARM64.Caller
