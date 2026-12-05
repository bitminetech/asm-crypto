import Proofs.KzgDomain.RISCVRootsEntry
import Proofs.KzgDomain.ARMRootsInvoke

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Kzg.RootsOfUnity.RISCV64 (Routine stackArea tableArea codeArea constants exponentPool rootOnePool
  multiplyPool powerOnePool generatorRadix)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canRead_cells_eq canWrite_cells_eq canExec_cells_eq)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.Keccak256 (byteLength)

theorem frame_cell {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (images base) s events t) (p : Addr) (outside : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step u t site op rest fetch grants later ih =>
    have kept := op.protected_cell u p grants outside
    have still : (((op.step u).mem.perm p).w && !((op.step u).mem.perm p).x) = false := by
      rw [op.permissions]
      exact outside
    exact (ih still).trans kept

private theorem remains_readable {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (images base) s events t) (p : Addr) (ready : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  induction run with
  | nil => exact ready
  | @step u t site op rest fetch grants later ih =>
    apply ih
    have read : (Access.read p .byte).permitted u.mem = true := by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ready
    cases op with
    | shiftRight => exact ready
    | core core =>
      have kept := Crypto.AES128CTR.RISCV64.Op.permitted_after core u (Access.read p .byte) read
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using kept

theorem Invocation.root_fixed {base : Addr} {s : CPU} (c : Invocation base s) {p : Addr}
    (inside : (rootScope base s).shared p) : (rootView base s).mem.cells p = s.mem.cells p :=
  (c.root_view_agrees.memory p (.inl inside)).trans (frame_cell c.first p (c.fixed_readonly (c.root_share p inside)))

private theorem Invocation.root_read {base : Addr} {s : CPU} (c : Invocation base s) {p : Addr}
    (inside : (rootScope base s).protected p) (ready : s.mem.canRead p 1 = true) :
    (rootView base s).mem.canRead p 1 = true := by
  have same : (rootView base s).mem.cells p = (rootEntry s).mem.cells p := c.root_view_agrees.memory p inside
  exact (Crypto.Kzg.Domain.ARM64.read_byte_of_cell same).trans (remains_readable c.first p ready)

private theorem Invocation.root_write {base : Addr} {s : CPU} (c : Invocation base s) {p : Addr}
    (inside : (rootScope base s).exclusive p) (ready : s.mem.canWrite p 1 = true) :
    (rootView base s).mem.canWrite p 1 = true := by
  have same := c.root_view_agrees.memory p (.inr inside)
  refine (Crypto.Kzg.Domain.ARM64.write_byte_of_cell same).trans ?_
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, c.root_permissions p] using ready

private theorem Invocation.root_pool_word {base : Addr} {s : CPU} (c : Invocation base s) {r : Region}
    (listed : r ∈ constants (rootsBase base)) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (rootView base s).mem.read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.root_fixed (.inr ⟨r, listed, caller_region_contains_offset _ (c.poolValid _ listed) _
    (by have := j.isLt; omega)⟩)

private theorem Invocation.root_pool_limbs {base : Addr} {s : CPU} (c : Invocation base s) {r : Region}
    (listed : r ∈ constants (rootsBase base)) (fits : 32 ≤ r.bytes) :
    readLimbs (rootView base s).mem r.base = readLimbs s.mem r.base :=
  block_read_same _ (c.poolValid _ listed) fits (fun _ h => c.root_fixed (.inr ⟨r, listed, h⟩))

set_option maxHeartbeats 5000000 in
theorem Invocation.native_roots {base : Addr} {s : CPU} (c : Invocation base s) :
    Crypto.Kzg.RootsOfUnity.RISCV64.Invocation (rootsBase base) (rootView base s) 4096 := by
  have stack : 432 ≤ ((rootView base s).reg 2#5).toNat := by
    change 432 ≤ ((rootEntry s).reg 2#5).toNat
    rw [root_entry_stack, BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat; have := c.enoughStack; omega)]
    change 432 ≤ (s.reg 2#5).toNat - 112
    have := c.enoughStack
    omega
  have aligned : ((rootView base s).reg 2#5).toNat % 16 = 0 := by
    change ((rootEntry s).reg 2#5).toNat % 16 = 0
    rw [root_entry_stack, BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat; have := c.enoughStack; omega)]
    change ((s.reg 2#5).toNat - 112) % 16 = 0
    have := c.enoughStack
    have := c.stackAlign
    omega
  have output : tableArea (rootView base s) 4096 = table s := root_table s
  refine {
    pc := c.root_edge.1
    validOrder := ⟨12, by decide, by decide, rfl⟩
    input := root_entry_size s
    code := ?_
    codeValid := c.rootCodeValid
    exec := ?_
    codeAligned := c.rootsAlign
    stackSize := stack
    stackAlign := aligned
    returnAlign := ?_
    tableAlign := ?_
    tableValid := output ▸ c.tableValid
    poolValid := c.poolValid
    stackCode := ?_
    tableCode := ?_
    stackPool := ?_
    tablePool := ?_
    stackTable := ?_
    stackRead := ?_
    stackWrite := ?_
    tableRead := ?_
    tableWrite := ?_
    poolRead := ?_
    exponentBytes := ?_
    tableOne := ?_
    powerOne := ?_
    radix := ?_
    modulus := ?_
    inverse := ?_
    permissions := c.root_view_permissions
  }
  · constructor
    · intro tag j within
      have hits := caller_region_contains_offset _ (c.rootCodeValid tag) j (by
        change j < byteLength tag.bytes + 2
        omega)
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (c.root_fixed (.inl ⟨tag, hits⟩)))).trans (c.rootsBytes.bytes tag j within)
    · intro tag j within
      have hits := caller_region_contains_offset _ (c.rootCodeValid tag) j (by
        change j < byteLength tag.bytes + 2
        omega)
      have same := c.root_fixed (.inl ⟨tag, hits⟩)
      change (rootView base s).mem.cells (tag.address (rootsBase base) + BitVec.ofNat 64 j) = _ at same
      simp only [Arm64.Memory.perm, same]
      exact c.rootsBytes.readOnly tag j within
  · intro tag
    apply (canExec_cells_eq _ _ _ _ (fun j fit => c.root_fixed (.inl ⟨tag,
      caller_region_contains_offset _ (c.rootCodeValid tag) j fit⟩))).trans (c.rootExec tag)
  · change ((rootEntry s).reg 1#5).toNat % 2 = 0
    rw [c.root_edge.2, BitVec.toNat_add]
    have := c.wrapperAlign
    change (base.toNat + 36) % 2 ^ 64 % 2 = 0
    omega
  · change ((rootEntry s).reg 10#5).toNat % 8 = 0
    rw [root_entry_destination]
    exact c.tableAlign
  · rintro r p ⟨stack, code⟩
    exact c.stackFixed p (c.root_inside p stack) (.inr (.inr (.inl ⟨r, code⟩)))
  · rintro r p ⟨dest, code⟩
    exact c.tableFixed p (output ▸ dest) (.inr (.inr (.inl ⟨r, code⟩)))
  · rintro r listed p ⟨stack, pool⟩
    exact c.stackFixed p (c.root_inside p stack) (.inr (.inr (.inr ⟨r, listed, pool⟩)))
  · rintro r listed p ⟨dest, pool⟩
    exact c.tableFixed p (output ▸ dest) (.inr (.inr (.inr ⟨r, listed, pool⟩)))
  · rintro p ⟨stack, dest⟩
    exact c.stackTable p ⟨c.root_inside p stack, output ▸ dest⟩
  · intro p inside
    exact c.root_read (.inr (.inl inside)) (c.stackRead p (c.root_inside p inside))
  · intro p inside
    exact c.root_write (.inl inside) (c.stackWrite p (c.root_inside p inside))
  · intro p inside
    exact c.root_read (.inr (.inr inside)) (c.tableRead p (output ▸ inside))
  · intro p inside
    exact c.root_write (.inr inside) (c.tableWrite p (output ▸ inside))
  · intro r listed p inside
    exact c.root_read (.inl (.inr ⟨r, listed, inside⟩)) (c.poolRead r listed p inside)
  · intro i
    exact (c.root_pool_word (r := exponentPool (rootsBase base)) (by simp [constants]) (8 * i.val)
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (c.exponentBytes i)
  · exact (c.root_pool_limbs (r := rootOnePool (rootsBase base)) (by simp [constants]) (by rfl)).trans c.tableOne
  · exact (c.root_pool_limbs (r := powerOnePool (rootsBase base)) (by simp [constants]) (by rfl)).trans c.powerOne
  · exact (congrArg (·.value)
      (c.root_pool_limbs (r := generatorRadix (rootsBase base)) (by simp [constants]) (by rfl))).trans c.radix
  · exact (c.root_pool_limbs (r := multiplyPool (rootsBase base)) (by simp [constants]) (by change 32 ≤ 40; decide)).trans c.modulus
  · exact (c.root_pool_word (r := multiplyPool (rootsBase base)) (by simp [constants]) 32 (by change 32 + 8 ≤ 40; decide)).trans c.inverse

end Crypto.Kzg.Domain.RISCV64
