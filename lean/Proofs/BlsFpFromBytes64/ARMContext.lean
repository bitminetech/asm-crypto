import Proofs.BlsFpFromBytes64.ARMInitial
import Proofs.BlsFp2Mul.ScalarMemory
import Proofs.HMACSHA256.RISCV64ShaEntry

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_canRead read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

structure Context (initial current : State) : Prop where
  perm : ∀ p, current.mem.perm p = initial.mem.perm p
  readable : ∀ p n, initial.mem.canRead p n = true → current.mem.canRead p n = true
  cells : ∀ p, ¬(output initial).Contains p → ¬(stack initial).Contains p →
    current.mem.cells p = initial.mem.cells p

theorem Context.read {initial current : State} (ctx : Context initial current) {p : Word} {n : Nat}
    (grant : initial.mem.canRead p n = true) : current.mem.canRead p n = true := ctx.readable p n grant

theorem Context.write {initial current : State} (ctx : Context initial current) {p : Word} {n : Nat}
    (grant : initial.mem.canWrite p n = true) : current.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  rw [allPerm_eq_of_perm ctx.perm]
  exact grant

theorem Context.table_words {base : Word} (c : Invocation base) {s : State} (ctx : Context c.cpu s)
    (table : Table) (size : 48 ≤ (tableRegion base table).bytes) :
    readWords s.mem (tableRegion base table).base = readWords c.cpu.mem (tableRegion base table).base := by
  have tableValid := c.tableValid table
  have valid : (fieldRegion (tableRegion base table).base).Valid := by
    change (tableRegion base table).base.toNat + _ ≤ 2 ^ 64 at tableValid
    change (tableRegion base table).base.toNat + 48 ≤ 2 ^ 64
    omega
  apply read_field_agree _ valid
  intro p hit
  have within : (tableRegion base table).Contains p := by
    have inside := hit.2
    change p.toNat < (tableRegion base table).base.toNat + 48 at inside
    exact ⟨hit.1, by omega⟩
  exact ctx.cells p (fun h => c.outputTable table p ⟨h, within⟩)
    (fun h => c.stackTable table p ⟨h, within⟩)

theorem Context.inverse {base : Word} (c : Invocation base) {s : State} (ctx : Context c.cpu s) :
    s.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  rw [← c.mulInverse]
  apply read64_eq_of_cells
  intro i
  have member : (tableRegion base .mulModulus).Contains
      (((tableRegion base .mulModulus).base + 48#64) + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.tableValid .mulModulus) _ (by
      change 48 + i.val < 56
      have := i.isLt
      omega)
  exact ctx.cells _ (fun h => c.outputTable .mulModulus _ ⟨h, member⟩)
    (fun h => c.stackTable .mulModulus _ ⟨h, member⟩)

theorem initialized_context {base : Word} (c : Invocation base) : Context c.cpu (initialized c.cpu) := by
  constructor
  · intro p
    rw [(initialized_facts c).memory]
    simp [loadingMemory, frameMem]
  · intro p n grant
    rw [(initialized_facts c).memory]
    unfold loadingMemory frameMem
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ grant)
  · intro p _ outside
    rw [(initialized_facts c).memory]
    exact loading_keeps_outside c 12 (by decide) p outside

end Crypto.BlsFpFromBytes64.ARM64
