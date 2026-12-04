import Proofs.X25519Invert.RISCV64Products

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff caller_read_of_bytes)

def tableBase (base : Addr) : Addr := base + BitVec.ofNat 64 exponentOffset

structure TableLoaded (base : Addr) (m : Arm64.Memory) : Prop where
  bytes : ∀ j < 32, m.read8 (tableBase base + BitVec.ofNat 64 j) = exponentBytes[j]!.toBitVec
  grant : ∀ j < 32, m.canRead (tableBase base + BitVec.ofNat 64 j) 1 = true
  readOnly : ∀ j < 32, ((m.perm (tableBase base + BitVec.ofNat 64 j)).w && !(m.perm (tableBase base + BitVec.ofNat 64 j)).x) = false

theorem TableLoaded.limb {base : Addr} {m : Arm64.Memory} (image : TableLoaded base m) (n : Nat) (fits : n < 4) :
    let p := tableBase base + BitVec.ofNat 64 (8 * n)
    m.canRead p 8 = true ∧ m.read64 p = exponentWord n := by
  let p := tableBase base + BitVec.ofNat 64 (8 * n)
  have bytes (j : Nat) (inside : j < 8) : m.read8 (p + BitVec.ofNat 64 j) = exponentBytes[8 * n + j]!.toBitVec := by
    change m.read8 (tableBase base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact image.bytes _ (by omega)
  have b0 := bytes 0 (by decide)
  have b1 := bytes 1 (by decide)
  have b2 := bytes 2 (by decide)
  have b3 := bytes 3 (by decide)
  have b4 := bytes 4 (by decide)
  have b5 := bytes 5 (by decide)
  have b6 := bytes 6 (by decide)
  have b7 := bytes 7 (by decide)
  simp only [BitVec.add_zero] at b0 b1 b2 b3 b4 b5 b6 b7
  refine ⟨?_, ?_⟩
  · apply caller_read_of_bytes
    intro j hj
    change m.canRead (tableBase base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j) 1 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact image.grant _ (by omega)
  · change m.read64 p = exponentWord n
    simp only [Arm64.Memory.read64, BitVec.add_zero]
    rw [b0, b1, b2, b3, b4, b5, b6, b7]
    interval_cases n <;> decide +kernel

private theorem TableLoaded.after {base : Addr} {s : CPU} {op : Op}
    (table : TableLoaded base s.mem) (permits : (op.accesses s).all (Access.permitted s.mem) = true) :
    TableLoaded base (op.step s).mem := by
  have cells (j : Nat) (inside : j < 32) := op.protected_cell s (tableBase base + BitVec.ofNat 64 j) permits
    (table.readOnly j inside)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [read8_of_cell _ (cells j hj)]
    exact table.bytes j hj
  · intro j hj
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Memory.perm, Arm64.Memory.isLazyFree, cells j hj] using table.grant j hj
  · intro j hj
    rw [op.permissions]
    exact table.readOnly j hj

theorem LinkedReplay.keeps_table {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : LinkedReplay base s events t) (table : TableLoaded base s.mem) : TableLoaded base t.mem := by
  induction path with
  | nil => exact table
  | step _ grants _ ih => exact ih (table.after grants)

end Crypto.X25519.Invert.RISCV64
