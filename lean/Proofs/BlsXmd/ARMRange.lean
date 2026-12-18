import Proofs.BlsXmd.ARMContext

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

def Same (before after : Arm64.Memory) (r : Region) :=
  ∀ p, r.Contains p → after.cells p = before.cells p

variable {m t u : Arm64.Memory} {r w : Region} {p : Address} {n i k : Nat} {a : ByteArray}

theorem part_byte (valid : r.Valid) (off len : Nat) (fits : off+len ≤ r.bytes)
    (j : Nat) (hit : j < len) :
    (regionSlice r off len).Contains (addr (addr r.base off) j) :=
  caller_region_contains_offset _ (regionSlice_valid _ _ _ valid fits) j hit

theorem part_mem (valid : r.Valid) (off len : Nat) (fits : off+len ≤ r.bytes)
    (j : Nat) (hit : j < len) : r.Contains (addr (addr r.base off) j) := by
  rw [addr_add]
  exact caller_region_contains_offset r valid _ (by omega)

theorem Same.refl (m : Arm64.Memory) (r : Region) : Same m m r := fun _ _ => rfl

theorem Same.trans (h : Same m t r) (g : Same t u r) : Same m u r :=
  fun p hit => (g p hit).trans (h p hit)

theorem Same.sub (h : Same m t r) (inc : ∀ q, w.Contains q → r.Contains q) : Same m t w :=
  fun p hit => h p (inc p hit)

theorem Same.bytes (h : Same m t r) (valid : r.Valid) (data : Holds m (addr r.base i) a)
    (fits : i+a.size ≤ r.bytes) : Holds t (addr r.base i) a := by
  intro j
  rw [← data j,Arm64.Memory.read8,Arm64.Memory.read8,h _ (part_mem valid _ _ fits j.val j.isLt)]

theorem Same.word (h : Same m t r) (valid : r.Valid) (i : Nat)
    (fits : i+8 ≤ r.bytes) : t.read64 (addr r.base i) = m.read64 (addr r.base i) :=
  read64_eq_of_cells _ (fun j => h _ (part_mem valid _ _ fits j.val j.isLt))

theorem Writes.apart (h : Writes m t (addr w.base i) n)
    (valid : w.Valid) (size : i+n ≤ w.bytes) (sep : r.Disjoint w) : Same m t r := by
  intro p hit
  apply h.cells
  intro j hj eq
  subst p
  exact sep _ ⟨hit,part_mem valid i n size j hj⟩

theorem Writes.within (h : Writes m t (addr w.base i) n)
    (valid : w.Valid) (size : i+n ≤ w.bytes) (sep : r.Disjoint (regionSlice w i n)) :
    Same m t r := by
  intro p hit
  apply h.cells
  intro j hj eq
  subst p
  exact sep _ ⟨hit,part_byte valid i n size j hj⟩

theorem Writes.away (h : Writes m t (addr p i) n)
    (data : Holds m (addr p k) a) (sep : k+a.size ≤ i ∨ i+n ≤ k)
    (left : k+a.size ≤ 2^64) (right : i+n ≤ 2^64) : Holds t (addr p k) a := by
  apply h.keep data
  intro j hj l hl
  rw [addr_add,addr_add]
  exact addr_neq p (by omega) (by omega) (by omega)

theorem Writes.word_away (h : Writes m t (addr p i) n)
    (sep : k+8 ≤ i ∨ i+n ≤ k) (left : k+8 ≤ 2^64) (right : i+n ≤ 2^64) :
    t.read64 (addr p k) = m.read64 (addr p k) := by
  apply read64_eq_of_cells
  intro j
  apply h.cells
  intro l hl
  change addr (addr p k) j.val ≠ _
  rw [addr_add,addr_add]
  exact addr_neq p (by omega) (by omega) (by omega)

theorem Holds.slice (valid : r.Valid)
    (size : i+a.size ≤ r.bytes) (h : Holds m (addr r.base i) a)
    (keep : Same m t (regionSlice r i a.size)) : Holds t (addr r.base i) a := by
  intro j
  rw [← h j,Arm64.Memory.read8,Arm64.Memory.read8,keep _ (part_byte valid _ _ size j.val j.isLt)]

theorem read_slice (valid : r.Valid) (size : i+8 ≤ r.bytes)
    (h : Same m t (regionSlice r i 8)) : t.read64 (addr r.base i) = m.read64 (addr r.base i) :=
  read64_eq_of_cells _ (fun j => h _ (part_byte valid _ _ size j.val j.isLt))

#print axioms part_byte
#print axioms part_mem
#print axioms Same.refl
#print axioms Same.trans
#print axioms Same.sub
#print axioms Same.bytes
#print axioms Same.word
#print axioms Writes.apart
#print axioms Writes.within
#print axioms Writes.away
#print axioms Writes.word_away
#print axioms Holds.slice
#print axioms read_slice

end Crypto.BlsXmd.ARM64
