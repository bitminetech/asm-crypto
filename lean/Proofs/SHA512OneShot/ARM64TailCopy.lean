import Proofs.SHA512Block.ARM64SeedCopyStep
import Proofs.ARM64.ImportedTailCopy

namespace Crypto.SHA512OneShot.ARM64

open Crypto.SHA512Block.ARM64 (seedCopyByte seedCopyTest seedCopyTest_effect seedCopyByte_effect)

open Crypto.ARM64.Imported (runDecoded canRead_write8 canWrite_write8 read8_write8 read8_of_cell
  cells_write8_outside byte128_address_inj address_delta)
open Crypto.Reference.SHA512Block (Word)

def copyPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded seedCopyByte (runDecoded seedCopyTest (copyPrefix s n))

def copyBuffer (s : Arm64.State) (total : Nat) := runDecoded seedCopyTest (copyPrefix s total)

structure CopyGrants (s : Arm64.State) (total : Nat) : Prop where
  fits : total ≤ 127
  count : s.readReg64 .x10 = BitVec.ofNat 64 total
  read : ∀ i : Fin total, s.mem.canRead (s.readReg64 .x20 + BitVec.ofNat 64 i.val) 1 = true
  write : ∀ i : Fin total, s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 i.val) 1 = true
  separate : ∀ i : Fin total, total ≤ (s.readReg64 .x20 + BitVec.ofNat 64 i.val - s.readReg64 .x11).toNat

structure CopyView (s out : Arm64.State) (total n : Nat) : Prop where
  pc : out.pc = s.pc
  source : out.readReg64 .x20 = s.readReg64 .x20 + BitVec.ofNat 64 n
  target : out.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 n
  left : out.readReg64 .x10 = BitVec.ofNat 64 total - BitVec.ofNat 64 n
  context : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  status : out.status = s.status
  read : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true
  write : ∀ p n, out.mem.canWrite p n = s.mem.canWrite p n
  contents : ∀ i < n, out.mem.read8 (s.readReg64 .x11 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i)
  outside : ∀ p, n ≤ (p - s.readReg64 .x11).toNat → out.mem.cells p = s.mem.cells p

private theorem testReg (s : Arm64.State) (r : Arm64.Reg) :
    (runDecoded seedCopyTest s).readReg64 r = s.readReg64 r := by
  have test := seedCopyTest_effect s
  unfold Arm64.State.readReg64
  cases r <;> simp [test.stack, test.regs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem copyPrefix_effect (s : Arm64.State) (total : Nat) (access : CopyGrants s total) (n : Nat) (fit : n ≤ total) :
    CopyView s (copyPrefix s n) total n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, fun _ _ h => h, fun _ _ => rfl,
      fun j hj => False.elim (by omega), fun _ _ => rfl⟩
    · rw [copyPrefix, BitVec.add_zero]
    · rw [copyPrefix, BitVec.add_zero]
    · rw [copyPrefix, BitVec.sub_zero]
      exact access.count
  | succ n ih =>
    let mid := copyPrefix s n
    let checked := runDecoded seedCopyTest mid
    let i : Fin total := ⟨n, by omega⟩
    have before := ih (by omega)
    have pass := seedCopyTest_effect mid
    have src : checked.readReg64 .x20 = s.readReg64 .x20 + BitVec.ofNat 64 n :=
      (testReg mid .x20).trans before.source
    have dst : checked.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 n :=
      (testReg mid .x11).trans before.target
    have read : checked.mem.canRead (checked.readReg64 .x20) 1 = true := by
      rw [src, pass.memory]
      exact before.read _ _ (access.read i)
    have write : checked.mem.canWrite (checked.readReg64 .x11) 1 = true := by
      rw [dst, pass.memory, before.write]
      exact access.write i
    have acted := seedCopyByte_effect checked read write
    have original : mid.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 n) =
        s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 n) :=
      read8_of_cell _ (before.outside _ (Nat.le_trans (by omega) (access.separate i)))
    have mem := acted.memory
    rw [src, dst, pass.memory, original] at mem
    have nonzero : mid.readReg64 .x10 ≠ 0#64 := by
      rw [before.left]
      intro empty
      have equal : BitVec.ofNat 64 total = BitVec.ofNat 64 n := by
        rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 total) (BitVec.ofNat 64 n), empty, BitVec.zero_add]
      have sizes := congrArg BitVec.toNat equal
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := access.fits; omega : total < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := access.fits; omega : n < 2 ^ 64)] at sizes
      omega
    change CopyView s (runDecoded seedCopyByte checked) total (n + 1)
    refine ⟨?_, ?_, ?_, ?_, acted.context.trans ((testReg mid .x19).trans before.context),
      acted.stack.trans (pass.stack.trans before.stack), acted.status.trans (pass.status.trans before.status),
      ?_, ?_, ?_, ?_⟩
    · rw [acted.pc, pass.pc, if_neg nonzero, BitVec.add_sub_cancel, before.pc]
    · rw [acted.source, src, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [acted.target, dst, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [acted.left, testReg, before.left, BitVec.ofNat_add, ← BitVec.sub_sub]
    · intro p k grant
      rw [mem]
      exact canRead_write8 _ _ _ _ _ (before.read p k grant)
    · intro p k
      rw [mem, canWrite_write8, before.write]
    · intro j hj
      rw [mem, read8_write8]
      by_cases last : j = n
      · rw [last, if_pos rfl]
      · have different : s.readReg64 .x11 + BitVec.ofNat 64 j ≠ s.readReg64 .x11 + BitVec.ofNat 64 n :=
          fun same => last ((byte128_address_inj _ ⟨j, by have := access.fits; omega⟩ ⟨n, by have := access.fits; omega⟩).mp same)
        rw [if_neg different]
        exact before.contents j (by omega)
    · intro p away
      rw [mem]
      have apart : p ≠ s.readReg64 .x11 + BitVec.ofNat 64 n := by
        intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := access.fits; omega : n < 2 ^ 64)] at away
        omega
      exact (cells_write8_outside _ _ _ _ apart).trans (before.outside p (by omega))

theorem copyBuffer_data (s : Arm64.State) (total : Nat) (access : CopyGrants s total) :
    (copyBuffer s total).pc = s.pc + 20#64 ∧
    (∀ i : Fin total, (copyBuffer s total).mem.read8 (s.readReg64 .x11 + BitVec.ofNat 64 i.val) =
      s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val)) ∧
    (∀ p, total ≤ (p - s.readReg64 .x11).toNat → (copyBuffer s total).mem.cells p = s.mem.cells p) := by
  have copied := copyPrefix_effect s total access total (by omega)
  have finish := seedCopyTest_effect (copyPrefix s total)
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [copyBuffer, finish.pc, copied.left, if_pos (BitVec.sub_self _), copied.pc]
  · intro i
    rw [copyBuffer, finish.memory]
    exact copied.contents i.val i.isLt
  · intro p away
    rw [copyBuffer, finish.memory]
    exact copied.outside p away

end Crypto.SHA512OneShot.ARM64
