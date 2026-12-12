import Proofs.KzgRootsOfUnity.Qualified.X86Regions

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

theorem Invocation.fixed_read {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    {r : Region} (listed : r ∈ fixedRegions base s) (p : Val) (inside : r.Contains p) :
    canonical p = true ∧ c.authority.readable p :=
  c.readable p (.inl ⟨r, listed, inside⟩)

theorem ScopedInvocation.fixed_unwritable {base : Val} {s : Cpu} {order : Nat} (c : ScopedInvocation base s order)
    {r : Region} (listed : r ∈ fixedRegions base s) (p : Val) (inside : r.Contains p) :
    ¬c.authority.writable p := by
  intro w
  rcases c.permissions.write p w with stack | output
  · exact c.stackFixed r listed p ⟨stack, inside⟩
  · exact c.tableFixed r listed p ⟨output, inside⟩

theorem ScopedInvocation.fixed_word {base : Val} {s t : Cpu} {order : Nat} (c : ScopedInvocation base s order)
    {events : List Event} (path : LinkedReplay base c.authority s events t)
    {r : Region} (listed : r ∈ fixedRegions base s) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    t.mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro i within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact path.keeps_unwritable _ (c.fixed_unwritable listed _
    (caller_region_contains_offset r (c.fixedValid r listed) _ (by omega)))

theorem ScopedInvocation.fixed_limbs {base : Val} {s t : Cpu} {order : Nat} (c : ScopedInvocation base s order)
    {events : List Event} (path : LinkedReplay base c.authority s events t)
    {r : Region} (listed : r ∈ fixedRegions base s) (fits : 32 ≤ r.bytes) :
    readLimbs t.mem r.base = readLimbs s.mem r.base := by
  have low := c.fixed_word path listed 0 (by omega)
  have a := c.fixed_word path listed 8 (by omega)
  have b := c.fixed_word path listed 16 (by omega)
  have d := c.fixed_word path listed 24 (by omega)
  change t.mem.readSize .q (r.base + 0#64) = s.mem.readSize .q (r.base + 0#64) at low
  change t.mem.readSize .q (r.base + 8#64) = s.mem.readSize .q (r.base + 8#64) at a
  change t.mem.readSize .q (r.base + 16#64) = s.mem.readSize .q (r.base + 16#64) at b
  change t.mem.readSize .q (r.base + 24#64) = s.mem.readSize .q (r.base + 24#64) at d
  rw [BitVec.add_zero] at low
  simp only [readLimbs, ← byteView_read64, low, a, b, d]

theorem Invocation.stack_read {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    {off len : Nat} (fits : off + len ≤ (stackArea s).bytes) (p : Val)
    (inside : (regionSlice (stackArea s) off len).Contains p) :
    canonical p = true ∧ c.authority.readable p :=
  c.readable p (.inr (.inl (regionSlice_inside _ _ _ c.stackValid fits p inside)))

theorem Invocation.stack_write {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    {off len : Nat} (fits : off + len ≤ (stackArea s).bytes) (p : Val)
    (inside : (regionSlice (stackArea s) off len).Contains p) :
    canonical p = true ∧ c.authority.writable p :=
  c.writable p (.inl (regionSlice_inside _ _ _ c.stackValid fits p inside))

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
