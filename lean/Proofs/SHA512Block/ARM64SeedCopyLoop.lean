import Proofs.SHA512Block.ARM64SeedUpdateSetup
import Proofs.ARM64.ImportedTailCopy

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded canRead_write8 canWrite_write8 read8_write8 read8_of_cell
  cells_write8_outside byte128_address_inj address_delta)
open Crypto.Reference.SHA512Block (Word)

def seedCopyPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded seedCopyByte (runDecoded seedCopyTest (seedCopyPrefix s n))

def copySeedBuffer (s : Arm64.State) := runDecoded seedCopyTest (seedCopyPrefix s 32)

structure SeedCopyGrants (s : Arm64.State) : Prop where
  count : s.readReg64 .x10 = 32#64
  read : ∀ i : Fin 32, s.mem.canRead (s.readReg64 .x20 + BitVec.ofNat 64 i.val) 1 = true
  write : ∀ i : Fin 32, s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 i.val) 1 = true
  separate : ∀ i : Fin 32, 32 ≤ (s.readReg64 .x20 + BitVec.ofNat 64 i.val - s.readReg64 .x11).toNat

structure SeedCopyView (s out : Arm64.State) (n : Nat) : Prop where
  pc : out.pc = s.pc
  source : out.readReg64 .x20 = s.readReg64 .x20 + BitVec.ofNat 64 n
  target : out.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 n
  left : out.readReg64 .x10 = 32#64 - BitVec.ofNat 64 n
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
theorem seedCopyPrefix_effect (s : Arm64.State) (access : SeedCopyGrants s) (n : Nat) (fit : n ≤ 32) :
    SeedCopyView s (seedCopyPrefix s n) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, fun _ _ h => h, fun _ _ => rfl,
      fun j hj => False.elim (by omega), fun _ _ => rfl⟩
    · rw [seedCopyPrefix, BitVec.add_zero]
    · rw [seedCopyPrefix, BitVec.add_zero]
    · rw [seedCopyPrefix, BitVec.sub_zero]
      exact access.count
  | succ n ih =>
    let mid := seedCopyPrefix s n
    let checked := runDecoded seedCopyTest mid
    let i : Fin 32 := ⟨n, by omega⟩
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
      have small : ∀ k : Fin 32, 32#64 - BitVec.ofNat 64 k.val ≠ 0#64 := by decide +kernel
      rw [before.left]
      exact small i
    change SeedCopyView s (runDecoded seedCopyByte checked) (n + 1)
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
          fun same => last ((byte128_address_inj _ ⟨j, by omega⟩ ⟨n, by omega⟩).mp same)
        rw [if_neg different]
        exact before.contents j (by omega)
    · intro p away
      rw [mem]
      have apart : p ≠ s.readReg64 .x11 + BitVec.ofNat 64 n := by
        intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at away
        omega
      exact (cells_write8_outside _ _ _ _ apart).trans (before.outside p (by omega))

theorem copySeedBuffer_data (s : Arm64.State) (access : SeedCopyGrants s) :
    (copySeedBuffer s).pc = s.pc + 20#64 ∧
    (∀ i : Fin 32, (copySeedBuffer s).mem.read8 (s.readReg64 .x11 + BitVec.ofNat 64 i.val) =
      s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val)) ∧
    (∀ p, 32 ≤ (p - s.readReg64 .x11).toNat → (copySeedBuffer s).mem.cells p = s.mem.cells p) := by
  have copied := seedCopyPrefix_effect s access 32 (by decide)
  have finish := seedCopyTest_effect (seedCopyPrefix s 32)
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [copySeedBuffer, finish.pc, copied.left, if_pos (by decide : 32#64 - 32#64 = 0#64), copied.pc]
  · intro i
    rw [copySeedBuffer, finish.memory]
    exact copied.contents i.val i.isLt
  · intro p away
    rw [copySeedBuffer, finish.memory]
    exact copied.outside p away

end Crypto.SHA512Block.ARM64
