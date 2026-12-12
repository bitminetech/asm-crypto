import Proofs.KzgRootsOfUnity.Qualified.RISCVEnter

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem ScopedInvocation.pool_cell {base : Addr} {s t : CPU} {order : Nat} (c : ScopedInvocation base s order)
    {events : List (List Access)} (run : LinkedReplay base s events t)
    {r : Region} (listed : r ∈ constants base s) (p : Addr) (inside : r.Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply run.keeps_fixed p
  cases h : (s.mem.perm p).w && !(s.mem.perm p).x
  · rfl
  · rcases c.permissions.write p h with stack | table
    · exact (c.stackPool r listed p ⟨stack, inside⟩).elim
    · exact (c.tablePool r listed p ⟨table, inside⟩).elim

theorem ScopedInvocation.pool_word {base : Addr} {s t : CPU} {order : Nat} (c : ScopedInvocation base s order)
    {events : List (List Access)} (run : LinkedReplay base s events t)
    {r : Region} (listed : r ∈ constants base s) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    t.mem.read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.pool_cell run listed _ (caller_region_contains_offset _ (c.poolValid _ listed) _ (by have := i.isLt; omega))

theorem Invocation.pool_read_word {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    {events : List (List Access)} (run : LinkedReplay base s events t)
    {r : Region} (listed : r ∈ constants base s) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    t.mem.canRead (r.base + BitVec.ofNat 64 off) 8 = true := by
  apply run.keeps_readable
  exact caller_region_read _ _ (c.poolValid _ listed) (c.poolRead _ listed) _ _ fits

theorem Invocation.stack_write_word {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    {events : List (List Access)} (run : LinkedReplay base s events t) (off : Nat)
    (fits : off + 8 ≤ (stackArea s).bytes) :
    t.mem.canWrite ((stackArea s).base + BitVec.ofNat 64 off) 8 = true := by
  rw [run.keeps_writable]
  exact caller_region_write _ _ c.stack_valid c.stackWrite _ _ fits

theorem add_aligned_8 {a b : Addr} (aAlign : a.toNat % 8 = 0) (bAlign : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

theorem exponent_base_aligned {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    (exponentAddress base).toNat % 8 = 0 :=
  add_aligned_8 c.codeAligned (by decide +kernel)

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
