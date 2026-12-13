import Proofs.BlsFp2MulStandard.X86ChildMemory

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read64)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpMul.X86_64 (savedBase pushed)

open Crypto.BlsFp2Mul (fieldRegion coefficientAddress coeff_valid coeff_inside slot_valid slot_inside)
theorem nested_read {sha : Bool} {base : Val} (c : Invocation sha base) (j : Nat) (fits : j < 8) :
    canonical ((nestedLink c.cpu).base + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((nestedLink c.cpu).base + BitVec.ofNat 64 j) :=
  c.readStack _ (nested_stack c _ (caller_region_contains_offset _ (nested_valid c) _ fits))

theorem pool_apart_destination {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (fieldRegion (Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.result)).Disjoint (poolRegion sha c.cpu site.op) := by
  intro q ⟨dest, constant⟩
  rcases in_result_region c site q dest with scratch | output
  · exact c.stackPool site.op q ⟨scratch_inside c q scratch, constant⟩
  · exact c.outputPool site.op q ⟨output, constant⟩

theorem pool_byte_access {sha : Bool} {base : Val} (c : Invocation sha base) (op : Operation)
    (i : Nat) (fits : i < (poolRegion sha c.cpu op).bytes) :
    canonical ((poolRegion sha c.cpu op).base + BitVec.ofNat 64 i) = true ∧
      c.authority.readable ((poolRegion sha c.cpu op).base + BitVec.ofNat 64 i) :=
  c.readPool op _ (caller_region_contains_offset _ (c.poolValid op) _ fits)

theorem call_link_region {sha : Bool} {start curr : Cpu} (site : Site) (ready : CallReady sha site start curr)
    (ptrs : Pointers start curr) : (actualEntry sha site start curr).regs.get .rsp = (nestedLink start).base := by
  rw [ready.stack, ptrs.scratch, nested_offset]

theorem link_apart_destination {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (i : Fin 8) :
    48 ≤ ((nestedLink c.cpu).base + BitVec.ofNat 64 i.val - Crypto.BlsFp2MulStandard.address (layout c.cpu) site.arguments.result).toNat := by
  have nested : (nestedLink c.cpu).Valid :=
    slice_valid _ 56 8 c.stackValid (by change _ ≤ 312; decide) (by decide)
  apply caller_outside_delta _ (result_field c site)
  intro dest
  apply child_apart_destination c site _ ⟨?_, dest⟩
  have same : nestedLink c.cpu = slice (childSpill c.cpu) 56 8 := by
      simp [nestedLink, childSpill, layout, slice]
  have atSlot := caller_region_contains_offset _ nested i.val i.isLt
  rw [same] at atSlot ⊢
  exact slice_inside _ 56 8 (child_valid c) (by change _ ≤ 64; decide) (by decide) _ atSlot

theorem pushed_word {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ready : CallReady sha site c.cpu curr) (ptrs : Pointers c.cpu curr) (r : Region)
    (valid : r.Valid) (separate : (childSpill c.cpu).Disjoint r) (off : Nat) (fits : off+8 ≤ r.bytes) :
    (pushed (actualEntry sha site c.cpu curr)).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      (actualEntry sha site c.cpu curr).mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells _
  intro j
  apply pushed_memory_frame c site ready ptrs
  intro p
  apply separate _ ⟨p, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := j.isLt; omega)

end Crypto.BlsFp2MulStandard.X86_64
