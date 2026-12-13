import Proofs.BlsG2Affine.RISCVSquare
import Proofs.BlsG2Affine.RISCVMulChild

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_mem restricted_read64)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

attribute [local irreducible] Crypto.BlsFp2SquareStandard.RISCV64.complete
  Crypto.BlsFp2MulStandard.RISCV64.complete

theorem kept_of_saved {s t : CPU}
    (platform : t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4)
    (saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) :
    Kept s t := by
  intro r held
  have located : ∀ r : Reg, r ∈ AbiRegs →
      r = 3 ∨ r = 4 ∨ ∃ i : Fin 13, r = (frameSlot i.val).register := by decide +kernel
  rcases located r held with rfl | rfl | ⟨i, rfl⟩
  · exact platform.1
  · exact platform.2
  · exact saved i

structure ShortResult {base : Addr} (c : Invocation base) (s t : CPU) (site : Site)
    (trace : List (List Access)) : Prop where
  path : Native c s trace t
  context : Context c t
  value : read (layout c.cpu) t.mem site.destination = site.operation.evaluate (read (layout c.cpu) s.mem)
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬(site.destination.area (layout c.cpu)).Contains p → t.mem.cells p = s.mem.cells p
  returns : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  kept : Kept s t

theorem ShortResult.direct {base : Addr} {c : Invocation base} {s t : CPU} {site : Site}
    {events : List (List Access)} (child : ShortResult c s t site events)
    (dst : site.destination = site.output) (span : afterBytes site = 0) : ChildResult c s t site events := by
  refine ⟨child.path, child.context, ⟨dst ▸ child.value, child.value, ?_⟩,
    fun p nc _ nd => child.outside p nc nd, ?_, child.stack, child.kept⟩
  · intro operand _ apart
    exact preserved_read (valid_layout c) apart.symm child.outside
  · simpa only [span, (show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero] using child.returns

private theorem view_coeffs (sc : BorrowScope) (s : CPU) (p : Addr) :
    BlsFp2Mul.coeffs (view sc s).mem p = BlsFp2Mul.coeffs s.mem p := by
  simp only [view_mem, BlsFp2Mul.coeffs, BlsFpNeg.ARM64.readWords, restricted_read64]

private theorem coeffs_values (s : CPU) (op : Operand) (l : Layout) :
    (BlsFp2Mul.coeffs s.mem (op.address l)).values = read l s.mem op := rfl

private theorem coeffs_bytes (c : BlsFp2Add.Coefficients) :
    BlsFp6MulV.representative c.bytes = c.values := by
  simp only [BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
    BlsFp2Add.Coefficients.values, ofLE_words]

theorem square_execution {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (output a : Operand) {off : Nat} (entry : Entered c.cpu s ⟨output, .square a⟩ off)
    (even : off % 2 = 0)
    (writable : (⟨output, .square a⟩ : Site).destination.buffer ≠ .input)
    (readA : a.buffer ≠ .output) (apartA : (⟨output, .square a⟩ : Site).destination ≠ a)
    (canonA : reduced (read (layout c.cpu) s.mem a))
    :
    ∃ out, ShortResult c s out ⟨output, .square a⟩ (Crypto.BlsFp2SquareStandard.RISCV64.trace (view (Crypto.BlsFp2SquareStandard.RISCV64.parameters s) s)) := by
  let dest := (⟨output, .square a⟩ : Site).destination
  let sc := Crypto.BlsFp2SquareStandard.RISCV64.parameters s
  let resources := square_resources c ctx output a entry even writable readA apartA canonA
  let call := Crypto.BlsFp2SquareStandard.RISCV64.clipped resources
  let small := Crypto.BlsFp2SquareStandard.RISCV64.complete call.cpu
  obtain ⟨native, result⟩ := Crypto.BlsFp2SquareStandard.RISCV64.full_execution call
  obtain ⟨out, replay, seen, after, frame⟩ := restore_square c native entry.pc s rfl ctx
  have dst := entry.argument1 dest rfl
  have xa := entry.argument0 a rfl
  have stack : Crypto.BlsFp2SquareStandard.RISCV64.stack s = childFrame c.cpu 384 := by
    change (⟨s.reg 2#5 - 384#64, 384⟩ : Region) = _
    rw [entry.pointers.work]; rfl
  have unchanged (p : Addr) (nc : ¬(layout c.cpu).child.Contains p)
      (nd : ¬(dest.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame
    rintro (data | spill)
    · change (⟨s.reg 11#5, 96⟩ : Region).Contains p at data
      rw [dst] at data
      exact nd data
    · exact nc (child_frame_inside c (by decide) p (stack ▸ spill))
  have reg (r : Reg) : out.reg r = small.reg r :=
    (view_register _ _ _).symm.trans (congrArg (fun q : CPU => q.reg r) seen.symm)
  refine ⟨out, ⟨replay, after, ?_, unchanged, (congrArg CPU.pc seen).symm.trans result.returns,
    (reg _).trans result.stack, kept_of_saved ⟨(reg _).trans result.platform.1, (reg _).trans result.platform.2⟩
      (fun j => (reg _).trans (result.saved j))⟩⟩
  let ca := BlsFp2Mul.coeffs s.mem (a.address (layout c.cpu))
  have validA : ca.canonical := canonA
  have eq := result.value
  change (BlsFp2Mul.coeffs small.mem (s.reg 11#5)).values =
    Crypto.BlsFp2SquareStandard.ethlibReference (BlsFp2Mul.coeffs (view sc s).mem (s.reg 10#5)).bytes at eq
  rw [show small = view sc out from seen, view_coeffs, view_coeffs, dst, xa, coeffs_values] at eq
  change read (layout c.cpu) out.mem dest = Crypto.BlsFp2SquareStandard.ethlibReference ca.bytes at eq
  rw [Crypto.BlsFp2SquareStandard.ethlib_agreement _ (by simpa only [BlsFp2Add.Coefficients.bytes, ofLE_words] using validA.1)
    (by simpa only [BlsFp2Add.Coefficients.bytes, ofLE_words] using validA.2), BlsFp6Inverse.square_agrees] at eq
  change read (layout c.cpu) out.mem dest =
    BlsFp6Mul.product (BlsFp6MulV.representative ca.bytes) (BlsFp6MulV.representative ca.bytes) at eq
  rw [coeffs_bytes] at eq
  exact eq

theorem multiply_execution {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (output a b : Operand) {off : Nat} (entry : Entered c.cpu s ⟨output, .multiply a b⟩ off)
    (even : off % 2 = 0)
    (writable : (⟨output, .multiply a b⟩ : Site).destination.buffer ≠ .input)
    (readA : a.buffer ≠ .output) (apartA : (⟨output, .multiply a b⟩ : Site).destination ≠ a)
    (canonA : reduced (read (layout c.cpu) s.mem a))
    (readB : b.buffer ≠ .output) (apartB : (⟨output, .multiply a b⟩ : Site).destination ≠ b)
    (canonB : reduced (read (layout c.cpu) s.mem b))
    :
    ∃ out, ShortResult c s out ⟨output, .multiply a b⟩ (Crypto.BlsFp2MulStandard.RISCV64.trace (view (Crypto.BlsFp2MulStandard.RISCV64.parameters s) s)) := by
  let dest := (⟨output, .multiply a b⟩ : Site).destination
  let sc := Crypto.BlsFp2MulStandard.RISCV64.parameters s
  let resources := multiply_resources c ctx output a b entry even writable readA apartA canonA readB apartB canonB
  let call := Crypto.BlsFp2MulStandard.RISCV64.clipped resources
  let small := Crypto.BlsFp2MulStandard.RISCV64.complete call.cpu
  obtain ⟨native, result⟩ := Crypto.BlsFp2MulStandard.RISCV64.full_execution call
  obtain ⟨out, replay, seen, after, frame⟩ := restore_multiply c native entry.pc s rfl ctx
  have dst := entry.argument2 dest rfl
  have xa := entry.argument0 a rfl
  have stack : Crypto.BlsFp2MulStandard.RISCV64.stack s = childFrame c.cpu 304 := by
    change (⟨s.reg 2#5 - 304#64, 304⟩ : Region) = _
    rw [entry.pointers.work]; rfl
  have unchanged (p : Addr) (nc : ¬(layout c.cpu).child.Contains p)
      (nd : ¬(dest.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame
    rintro (data | spill)
    · change (⟨s.reg 12#5, 96⟩ : Region).Contains p at data
      rw [dst] at data
      exact nd data
    · exact nc (child_frame_inside c (by decide) p (stack ▸ spill))
  have reg (r : Reg) : out.reg r = small.reg r :=
    (view_register _ _ _).symm.trans (congrArg (fun q : CPU => q.reg r) seen.symm)
  refine ⟨out, ⟨replay, after, ?_, unchanged, (congrArg CPU.pc seen).symm.trans result.returns,
    (reg _).trans result.stack, kept_of_saved ⟨(reg _).trans result.platform.1, (reg _).trans result.platform.2⟩
      (fun j => (reg _).trans (result.saved j))⟩⟩
  let ca := BlsFp2Mul.coeffs s.mem (a.address (layout c.cpu))
  have validA : ca.canonical := canonA
  have eq := result.value
  change (BlsFp2Mul.coeffs small.mem (s.reg 12#5)).values =
    Crypto.BlsFp2MulStandard.ethlibReference (BlsFp2Mul.coeffs (view sc s).mem (s.reg 10#5)).bytes
      (BlsFp2Mul.coeffs (view sc s).mem (s.reg 11#5)).bytes at eq
  have xb := entry.argument1 b rfl
  rw [show small = view sc out from seen, view_coeffs, view_coeffs, view_coeffs, dst, xa, xb, coeffs_values] at eq
  let cb := BlsFp2Mul.coeffs s.mem (b.address (layout c.cpu))
  have validB : cb.canonical := canonB
  change read (layout c.cpu) out.mem dest = Crypto.BlsFp2MulStandard.ethlibReference ca.bytes cb.bytes at eq
  rw [Crypto.BlsFp2MulStandard.ethlib_agreement _ _ (by simpa only [BlsFp2Add.Coefficients.bytes, ofLE_words] using validA.1)
    (by simpa only [BlsFp2Add.Coefficients.bytes, ofLE_words] using validA.2)
    (by simpa only [BlsFp2Add.Coefficients.bytes, ofLE_words] using validB.1)
    (by simpa only [BlsFp2Add.Coefficients.bytes, ofLE_words] using validB.2),
    ← BlsFp6Mul.product_reference, coeffs_bytes, coeffs_bytes] at eq
  exact eq

end Crypto.BlsG2Affine.RISCV64
