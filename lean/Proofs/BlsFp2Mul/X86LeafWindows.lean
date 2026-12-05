import Proofs.BlsFp2Mul.X86ChildMemory

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read64)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpMul.X86_64 (savedBase pushed)

theorem operand_fields {base : Val} (c : Invocation base) (site : CallSite) :
    (fieldRegion ((layout c.cpu).resolve site.arguments.left)).Valid ∧
    (fieldRegion ((layout c.cpu).resolve site.arguments.right)).Valid := by
  have v := layout_valid c
  cases site
  · exact ⟨coeff_valid _ v.inputA 0, coeff_valid _ v.inputB 0⟩
  · exact ⟨coeff_valid _ v.inputA 1, coeff_valid _ v.inputB 1⟩
  · exact ⟨coeff_valid _ v.inputA 0, coeff_valid _ v.inputA 1⟩
  · exact ⟨coeff_valid _ v.inputB 0, coeff_valid _ v.inputB 1⟩
  · exact ⟨slot_valid v 2, slot_valid v 3⟩
  · exact ⟨slot_valid v 2, slot_valid v 0⟩
  · exact ⟨slot_valid v 2, slot_valid v 1⟩
  · exact ⟨slot_valid v 0, slot_valid v 1⟩

theorem in_result_region {base : Val} (c : Invocation base) (site : CallSite) (q : Val)
    (hit : (fieldRegion ((layout c.cpu).resolve site.arguments.destination)).Contains q) :
    (wrapperSlot c.cpu).Contains q ∨ (outputRegion c.cpu).Contains q := by
  have v := layout_valid c
  cases site
  · exact .inl (slot_inside v 0 _ hit)
  · exact .inl (slot_inside v 1 _ hit)
  · exact .inl (slot_inside v 2 _ hit)
  · exact .inl (slot_inside v 3 _ hit)
  · exact .inl (slot_inside v 2 _ hit)
  · exact .inl (slot_inside v 2 _ hit)
  · exact .inl (slot_inside v 2 _ hit)
  · exact .inr (coeff_inside _ v.output 0 _ hit)

private theorem child_apart_operand {base : Val} (c : Invocation base) (p : Val) (valid : (pairRegion p).Valid)
    (separate : (stackRegion c.cpu).Disjoint (pairRegion p)) (i : Fin 2) :
    (childSpill c.cpu).Disjoint (fieldRegion (coefficientAddress p i)) :=
  fun q ⟨a,b⟩ => separate _ ⟨child_contained c q a, coeff_inside _ valid i _ b⟩

theorem child_apart_operands {base : Val} (c : Invocation base) (site : CallSite) :
    (childSpill c.cpu).Disjoint (fieldRegion ((layout c.cpu).resolve site.arguments.left)) ∧
    (childSpill c.cpu).Disjoint (fieldRegion ((layout c.cpu).resolve site.arguments.right)) := by
  have a := child_apart_operand c _ c.leftValid c.stackLeft
  have b := child_apart_operand c _ c.rightValid c.stackRight
  cases site
  · exact ⟨a 0, b 0⟩
  · exact ⟨a 1, b 1⟩
  · exact ⟨a 0, a 1⟩
  · exact ⟨b 0, b 1⟩
  · exact ⟨child_slot c 2, child_slot c 3⟩
  · exact ⟨child_slot c 2, child_slot c 0⟩
  · exact ⟨child_slot c 2, child_slot c 1⟩
  · exact ⟨child_slot c 0, child_slot c 1⟩

theorem child_apart_destination {base : Val} (c : Invocation base) (site : CallSite) :
    (childSpill c.cpu).Disjoint (fieldRegion ((layout c.cpu).resolve site.arguments.destination)) := by
  intro q ⟨child, result⟩
  rcases in_result_region c site q result with scratch | output
  · exact child_apart_work c q ⟨child, scratch⟩
  · exact c.stackOutput q ⟨child_contained c q child, output⟩

theorem pool_apart_destination {base : Val} (c : Invocation base) (site : CallSite) :
    (fieldRegion ((layout c.cpu).resolve site.arguments.destination)).Disjoint (poolRegion c.cpu) := by
  intro q ⟨dest, constant⟩
  rcases in_result_region c site q dest with scratch | output
  · exact c.stackPool q ⟨wrapper_in_stack c q scratch, constant⟩
  · exact c.outputPool q ⟨output, constant⟩

theorem pool_byte_access {base : Val} (c : Invocation base) (i : Nat) (fits : i < 56) :
    canonical ((poolRegion c.cpu).base + BitVec.ofNat 64 i) = true ∧
      c.authority.readable ((poolRegion c.cpu).base + BitVec.ofNat 64 i) :=
  c.readPool _ (caller_region_contains_offset _ c.poolValid _ fits)

theorem call_link_region {start curr : Cpu} (site : CallSite) (ready : CallReady site start curr)
    (ptrs : Pointers start curr) : (actualEntry site start curr).regs.get .rsp = (nestedLink start).base := by
  rw [ready.stack, ptrs.work, nested_offset]

theorem link_apart_destination {base : Val} (c : Invocation base) (site : CallSite) (i : Fin 8) :
    48 ≤ ((nestedLink c.cpu).base + BitVec.ofNat 64 i.val - (layout c.cpu).resolve site.arguments.destination).toNat := by
  have nested : (nestedLink c.cpu).Valid :=
    slice_valid _ 56 8 c.stackValid (by change _ ≤ 312; decide) (by decide)
  apply caller_outside_delta _ (result_field c site)
  intro dest
  apply child_apart_destination c site _ ⟨?_, dest⟩
  have same : nestedLink c.cpu = slice (childSpill c.cpu) 56 8 := rfl
  have atSlot := caller_region_contains_offset _ nested i.val i.isLt
  rw [same] at atSlot
  exact slice_inside _ 56 8 (child_valid c) (by change _ ≤ 64; decide) (by decide) _ atSlot

theorem pushed_word {base : Val} (c : Invocation base) {curr : Cpu} (site : CallSite)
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

end Crypto.BlsFp2Mul.X86_64
