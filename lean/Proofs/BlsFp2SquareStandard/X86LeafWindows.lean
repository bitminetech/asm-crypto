import Proofs.BlsFp2SquareStandard.X86ChildMemory

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read64)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpMul.X86_64 (savedBase pushed)

open Crypto.BlsFp2Mul (fieldRegion coefficientAddress coeff_valid coeff_inside slot_valid slot_inside)
open Crypto.BlsFp2SquareStandard.ARM64 (Window Left Right Destination actual_windows)

theorem wrapper_in_stack {sha : Bool} {base : Val} (c : Invocation sha base) (q : Val) :
    (wrapperSlot c.cpu).Contains q → (stackRegion c.cpu).Contains q := scratch_inside c q

theorem known_field {sha : Bool} {base : Val} (c : Invocation sha base) (w : Window) :
    (fieldRegion (w.base (layout c.cpu))).Valid := by
  cases w
  · exact coeff_valid _ c.inputValid _
  · exact slot_valid (layout_valid c).asMul _
  · exact coeff_valid _ c.outputValid _

theorem window_hit {sha : Bool} {base : Val} (c : Invocation sha base) (w : Window) (q : Val)
    (j : (fieldRegion (w.base (layout c.cpu))).Contains q) :
    (match w with
      | .input _ => inputRegion c.cpu
      | .scratch _ => wrapperSlot c.cpu
      | .output _ => outputRegion c.cpu).Contains q := by
  cases w
  · exact coeff_inside _ c.inputValid _ q j
  · exact slot_inside (layout_valid c).asMul _ q j
  · exact coeff_inside _ c.outputValid _ q j

theorem result_field {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (fieldRegion ((layout c.cpu).resolve site.arguments.result)).Valid := by
  rw [(actual_windows _ site).1]
  exact known_field c (Destination site)

theorem operand_fields {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (fieldRegion ((layout c.cpu).resolve site.arguments.left)).Valid ∧
    (fieldRegion ((layout c.cpu).resolve site.arguments.right)).Valid := by
  rw [(actual_windows _ site).2.1, (actual_windows _ site).2.2]
  exact ⟨known_field c (Left site), known_field c (Right site)⟩

theorem in_result_region {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (q : Val)
    (hit : (fieldRegion ((layout c.cpu).resolve site.arguments.result)).Contains q) :
    (wrapperSlot c.cpu).Contains q ∨ (outputRegion c.cpu).Contains q := by
  rw [(actual_windows _ site).1] at hit
  have inside := window_hit c (Destination site) q hit
  cases site
  · exact .inl inside
  · exact .inl inside
  · exact .inl inside
  · exact .inr inside
  · exact .inr inside

theorem child_apart_operands {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldRegion ((layout c.cpu).resolve site.arguments.left)) ∧
    (childSpill c.cpu).Disjoint (fieldRegion ((layout c.cpu).resolve site.arguments.right)) := by
  have away (w : Window) : (childSpill c.cpu).Disjoint (fieldRegion (w.base (layout c.cpu))) := by
    intro q ⟨spill, cell⟩
    have known := window_hit c w q cell
    cases w
    · exact c.stackInput q ⟨child_contained c q spill, known⟩
    · exact child_apart_work c q ⟨spill, known⟩
    · exact c.stackOutput q ⟨child_contained c q spill, known⟩
  rw [(actual_windows _ site).2.1, (actual_windows _ site).2.2]
  exact ⟨away (Left site), away (Right site)⟩

private theorem byte_inside {sha : Bool} {base : Val} (c : Invocation sha base) (w : Window) (i : Nat) (fits : i < 48) :
    (fieldRegion (w.base (layout c.cpu))).Contains (w.base (layout c.cpu) + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ (known_field c w) _ fits

private theorem read_input {sha : Bool} {base : Val} (c : Invocation sha base) (i : Fin 2) (j : Nat) (fits : j < 48) :
    let addr := (Window.input i).base (layout c.cpu) + BitVec.ofNat 64 j
    canonical addr = true ∧ c.authority.readable addr :=
  c.readInput _ (window_hit c (.input i) _ (byte_inside c (.input i) j fits))

private theorem read_scratch {sha : Bool} {base : Val} (c : Invocation sha base) (i : Fin 4) (j : Nat) (fits : j < 48) :
    let addr := (Window.scratch i).base (layout c.cpu) + BitVec.ofNat 64 j
    canonical addr = true ∧ c.authority.readable addr :=
  c.readStack _ (scratch_inside c _ (window_hit c (.scratch i) _ (byte_inside c (.scratch i) j fits)))

private theorem write_scratch {sha : Bool} {base : Val} (c : Invocation sha base) (i : Fin 4) (j : Nat) (fits : j < 48) :
    let addr := (Window.scratch i).base (layout c.cpu) + BitVec.ofNat 64 j
    canonical addr = true ∧ c.authority.writable addr :=
  c.writeStack _ (scratch_inside c _ (window_hit c (.scratch i) _ (byte_inside c (.scratch i) j fits)))

private theorem write_output {sha : Bool} {base : Val} (c : Invocation sha base) (i : Fin 2) (j : Nat) (fits : j < 48) :
    let addr := (Window.output i).base (layout c.cpu) + BitVec.ofNat 64 j
    canonical addr = true ∧ c.authority.writable addr :=
  c.writeOutput _ (window_hit c (.output i) _ (byte_inside c (.output i) j fits))

theorem operand_bytes {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (j : Nat) (fits : j < 48) :
    let a := (layout c.cpu).resolve site.arguments.left + BitVec.ofNat 64 j
    let b := (layout c.cpu).resolve site.arguments.right + BitVec.ofNat 64 j
    (canonical a = true ∧ c.authority.readable a) ∧ (canonical b = true ∧ c.authority.readable b) := by
  have w := actual_windows (layout c.cpu) site
  change (_ ∧ _) ∧ (_ ∧ _)
  rw [w.2.1, w.2.2]
  cases site
  · exact ⟨read_input c 0 j fits, read_input c 1 j fits⟩
  · exact ⟨read_input c 0 j fits, read_input c 1 j fits⟩
  · exact ⟨read_input c 0 j fits, read_input c 1 j fits⟩
  · exact ⟨read_scratch c 0 j fits, read_scratch c 1 j fits⟩
  · exact ⟨read_scratch c 2 j fits, read_scratch c 2 j fits⟩

theorem result_bytes {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (j : Nat) (fits : j < 48) :
    let a := (layout c.cpu).resolve site.arguments.result + BitVec.ofNat 64 j
    canonical a = true ∧ c.authority.writable a := by
  change _ ∧ _
  rw [(actual_windows _ site).1]
  cases site
  · exact write_scratch c 0 j fits
  · exact write_scratch c 1 j fits
  · exact write_scratch c 2 j fits
  · exact write_output c 0 j fits
  · exact write_output c 1 j fits

theorem preliminary_bytes {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (op : site.op = .add)
    (j : Nat) (fits : j < 48) :
    let a := (layout c.cpu).resolve site.arguments.result + BitVec.ofNat 64 j
    canonical a = true ∧ c.authority.readable a := by
  change _ ∧ _
  rw [(actual_windows _ site).1]
  cases site <;> simp only [Site.op, reduceCtorEq] at op
  · exact read_scratch c 0 j fits
  · exact c.reloadHigh _ (byte_inside c (.output 1) j fits)

theorem nested_read {sha : Bool} {base : Val} (c : Invocation sha base) (j : Nat) (fits : j < 8) :
    canonical ((nestedLink c.cpu).base + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((nestedLink c.cpu).base + BitVec.ofNat 64 j) :=
  c.readStack _ (nested_stack c _ (caller_region_contains_offset _ (nested_valid c) _ fits))

theorem child_apart_destination {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldRegion ((layout c.cpu).resolve site.arguments.result)) := by
  intro q ⟨child, result⟩
  rcases in_result_region c site q result with scratch | output
  · exact child_apart_work c q ⟨child, scratch⟩
  · exact c.stackOutput q ⟨child_contained c q child, output⟩

theorem pool_apart_destination {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (fieldRegion ((layout c.cpu).resolve site.arguments.result)).Disjoint (poolRegion sha c.cpu site.op) := by
  intro q ⟨dest, constant⟩
  rcases in_result_region c site q dest with scratch | output
  · exact c.stackPool site.op q ⟨wrapper_in_stack c q scratch, constant⟩
  · exact c.outputPool site.op q ⟨output, constant⟩

theorem pool_byte_access {sha : Bool} {base : Val} (c : Invocation sha base) (op : Operation)
    (i : Nat) (fits : i < (poolRegion sha c.cpu op).bytes) :
    canonical ((poolRegion sha c.cpu op).base + BitVec.ofNat 64 i) = true ∧
      c.authority.readable ((poolRegion sha c.cpu op).base + BitVec.ofNat 64 i) :=
  c.readPool op _ (caller_region_contains_offset _ (c.poolValid op) _ fits)

theorem call_link_region {sha : Bool} {start curr : Cpu} (site : Site) (ready : CallReady sha site start curr)
    (ptrs : Pointers start curr) : (actualEntry site start curr).regs.get .rsp = (nestedLink start).base := by
  rw [ready.stack, ptrs.scratch, nested_offset]

theorem link_apart_destination {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (i : Fin 8) :
    48 ≤ ((nestedLink c.cpu).base + BitVec.ofNat 64 i.val - (layout c.cpu).resolve site.arguments.result).toNat := by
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

end Crypto.BlsFp2SquareStandard.X86_64
