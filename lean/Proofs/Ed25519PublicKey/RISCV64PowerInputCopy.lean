import Proofs.Ed25519PublicKey.RISCV64PowerBaseRead

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (Op execute execute_keeps_register reservedStack savedBase)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)

structure PowerInputCopyGeometry (s : CPU) : Prop where
  saved : ∀ i : Fin 32, 104 ≤
    (s.reg 11#5 + BitVec.ofNat 64 i.val - savedBase s).toNat
  snapshot : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    ((powerSnapshotStart s).reg 11#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      snapshotBase (powerSnapshotStart s) 0).toNat

private theorem snapshotStart_args (s : CPU) :
    (powerSnapshotStart s).reg 11#5 = s.reg 11#5 ∧ (powerSnapshotStart s).mem =
      (powerEntrySaved s).mem := by
  have inSaved : (powerEntrySaved s).reg 11#5 = s.reg 11#5 := by
    unfold powerEntrySaved CPU.reg
    rw [(Crypto.Poly1305.RISCV64.caller_enter_execution s 64).1]
    change (s.put 2#5 (reservedStack s 64)).reg 11#5 = _
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  have setup (u : CPU) : (execute powerEntryArgs u).mem = u.mem := rfl
  exact ⟨(execute_keeps_register powerEntryArgs _ 11#5 (by decide +kernel)).trans inSaved, setup _⟩

private theorem snapshotSource_words (s : CPU) (separate : PowerInputCopyGeometry s) (i : Fin 4) :
    snapshotWord (powerSnapshotStart s) 11#5 i.val =
      s.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * i.val)) := by
  unfold snapshotWord
  rw [(snapshotStart_args s).1, (snapshotStart_args s).2, powerEntrySaved,
    (Crypto.Poly1305.RISCV64.caller_enter_execution s 64).2.2]
  apply read64_eq_of_cells
  intro j
  have away := separate.saved ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at away
  exact writeWords_outside _ _ _ 13 _ away

private theorem powerAccumulatorSet_keepsBase (s : CPU) :
    powerBase (execute powerSetAccumulator s) = powerBase s := by
  have stack : (execute powerSetAccumulator s).reg 2#5 = s.reg 2#5 :=
    execute_keeps_register _ _ _ (by decide +kernel)
  unfold powerBase
  rw [stack]
  apply fieldAt_agrees
  intro j
  have arithmetic (off : Nat) (lo : 32 ≤ off) (hi : off ≤ 56) :
      8 ≤ (s.reg 2#5 + BitVec.ofNat 64 j.val - (s.reg 2#5 + BitVec.ofNat 64 off)).toNat := by
    have cancel (a b : Addr) : s.reg 2#5 + a - (s.reg 2#5 + b) = a - b := by
      apply BitVec.sub_eq_iff_eq_add.mpr
      calc
        s.reg 2#5 + a = a + s.reg 2#5 := by ac_rfl
        _ = ((a - b) + b) + s.reg 2#5 := by rw [BitVec.sub_add_cancel]
        _ = (a - b) + (s.reg 2#5 + b) := by ac_rfl
    rw [cancel, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := j.isLt; omega), Nat.mod_eq_of_lt (by omega)]
    have bound := j.isLt
    omega
  rw [accumulator_memory,
    Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (arithmetic 56 (by decide) (by decide)),
    Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (arithmetic 48 (by decide) (by decide)),
    Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (arithmetic 40 (by decide) (by decide)),
    Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (arithmetic 32 (by decide) (by decide))]

set_option maxRecDepth 8192 in
theorem powerEntered_base (s : CPU) (g : PowerInputCopyGeometry s) :
    powerBase (powerEntered s) = fieldAt s (s.reg 11#5) := by
  let mid := powerSnapshotStart s
  let copied := execute (snapshotCode 11#5 0 4) mid
  rw [powerEntryShape, powerAccumulatorSet_keepsBase]
  have m := snapshot_effect_bounded mid 11#5 (by decide) 0 4 g.snapshot
  have ptr : copied.reg 2#5 = mid.reg 2#5 := m.preserved 2#5 (by decide)
  have word (i : Fin 4) : copied.mem.read64 (mid.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * i.val)) := by
    have base : snapshotBase mid 0 = mid.reg 2#5 := by simp [snapshotBase]
    rw [m.memory, ← base]
    exact (writeWords_word _ _ _ 4 i.val i.isLt (by decide)).trans (snapshotSource_words s g i)
  have a : copied.mem.read64 (mid.reg 2#5) = s.mem.read64 (s.reg 11#5) := by
    simpa using word ⟨0, by decide⟩
  have b : copied.mem.read64 (mid.reg 2#5 + 8) = s.mem.read64 (s.reg 11#5 + 8) := word ⟨1, by decide⟩
  have c : copied.mem.read64 (mid.reg 2#5 + 16) = s.mem.read64 (s.reg 11#5 + 16) := word ⟨2, by decide⟩
  have d : copied.mem.read64 (mid.reg 2#5 + 24) = s.mem.read64 (s.reg 11#5 + 24) := word ⟨3, by decide⟩
  change fieldAt copied (copied.reg 2#5) = fieldAt s (s.reg 11#5)
  unfold fieldAt memoryWords
  rw [ptr, a, b, c, d]

end Crypto.Ed25519.PublicKey.RISCV64
