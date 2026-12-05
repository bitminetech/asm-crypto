import Proofs.BlsFp2MulFp.X86ChildMemory

namespace Crypto.BlsFp2MulFp.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFp2Mul (fieldRegion coefficientAddress coeff_valid coeff_inside)
open Crypto.BlsFp2MulFp.ARM64 (Destination Left Right)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpMul.X86_64 (pushed)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem result_field {base : Val} (c : Invocation base) (site : Site) :
    (fieldRegion ((Destination site).base (layout c.cpu))).Valid :=
  coeff_valid _ c.outputValid site.index

theorem operand_fields {base : Val} (c : Invocation base) (site : Site) :
    (fieldRegion ((Left site).base (layout c.cpu))).Valid ∧
    (fieldRegion ((Right site).base (layout c.cpu))).Valid :=
  ⟨coeff_valid _ c.inputValid site.index, c.scalarValid⟩

theorem child_apart_operands {base : Val} (c : Invocation base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldRegion ((Left site).base (layout c.cpu))) ∧
    (childSpill c.cpu).Disjoint (fieldRegion ((Right site).base (layout c.cpu))) :=
  ⟨fun p both => c.stackInput p
    ⟨child_contained c p both.1, coeff_inside _ c.inputValid site.index p both.2⟩,
   fun p both => c.stackScalar p ⟨child_contained c p both.1, both.2⟩⟩

theorem operand_bytes {base : Val} (c : Invocation base) (site : Site) (j : Nat) (fits : j < 48) :
    (canonical ((Left site).base (layout c.cpu) + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((Left site).base (layout c.cpu) + BitVec.ofNat 64 j)) ∧
    (canonical ((Right site).base (layout c.cpu) + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((Right site).base (layout c.cpu) + BitVec.ofNat 64 j)) := by
  have good := operand_fields c site
  exact ⟨c.readInput _ (coeff_inside _ c.inputValid site.index _
    (caller_region_contains_offset _ good.1 _ fits)),
    c.readScalar _ (caller_region_contains_offset _ good.2 _ fits)⟩

theorem result_bytes {base : Val} (c : Invocation base) (site : Site) (j : Nat) (fits : j < 48) :
    canonical ((Destination site).base (layout c.cpu) + BitVec.ofNat 64 j) = true ∧
      c.authority.writable ((Destination site).base (layout c.cpu) + BitVec.ofNat 64 j) :=
  c.writeOutput _ (coeff_inside _ c.outputValid site.index _
    (caller_region_contains_offset _ (result_field c site) _ fits))

theorem nested_read {base : Val} (c : Invocation base) (j : Nat) (fits : j < 8) :
    canonical ((nestedLink c.cpu).base + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((nestedLink c.cpu).base + BitVec.ofNat 64 j) :=
  c.readStack _ (nested_stack c _ (caller_region_contains_offset _ (nested_valid c) _ fits))

theorem child_apart_destination {base : Val} (c : Invocation base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldRegion ((Destination site).base (layout c.cpu))) := by
  intro q ⟨child, result⟩
  exact c.stackOutput q ⟨child_contained c q child, coeff_inside _ c.outputValid site.index q result⟩

theorem pool_byte_access {base : Val} (c : Invocation base) (i : Nat) (fits : i < 56) :
    canonical ((poolRegion c.cpu).base + BitVec.ofNat 64 i) = true ∧
      c.authority.readable ((poolRegion c.cpu).base + BitVec.ofNat 64 i) :=
  c.readPool _ (caller_region_contains_offset _ c.poolValid _ fits)

theorem call_link_region {start curr : Cpu} (site : Site) (ready : CallReady site start curr)
    (ptrs : Pointers start curr) : (actualEntry site start curr).regs.get .rsp = (nestedLink start).base := by
  rw [ready.stack, ptrs.stack, nested_offset]

theorem link_apart_destination {base : Val} (c : Invocation base) (site : Site) (i : Fin 8) :
    48 ≤ ((nestedLink c.cpu).base + BitVec.ofNat 64 i.val - (Destination site).base (layout c.cpu)).toNat := by
  have nested : (nestedLink c.cpu).Valid :=
    slice_valid _ 56 8 c.stackValid (by change _ ≤ 120; decide) (by decide)
  apply caller_outside_delta _ (result_field c site)
  intro dest
  apply child_apart_destination c site _ ⟨?_, dest⟩
  have same : nestedLink c.cpu = slice (childSpill c.cpu) 56 8 := by
      simp [nestedLink, childSpill, layout, slice]
  have atSlot := caller_region_contains_offset _ nested i.val i.isLt
  rw [same] at atSlot ⊢
  exact slice_inside _ 56 8 (child_valid c) (by change _ ≤ 64; decide) (by decide) _ atSlot

theorem pushed_word {base : Val} (c : Invocation base) {curr : Cpu} (site : Site)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (r : Region)
    (valid : r.Valid) (separate : (childSpill c.cpu).Disjoint r) (off : Nat) (fits : off+8 ≤ r.bytes) :
    (pushed (actualEntry site c.cpu curr)).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      (actualEntry site c.cpu curr).mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells _
  intro j
  apply pushed_memory_frame c site ready ptrs
  intro p
  apply separate _ ⟨p, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := j.isLt; omega)

end Crypto.BlsFp2MulFp.X86_64
