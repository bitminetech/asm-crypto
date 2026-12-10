import Proofs.BlsFp2SignBit.RISCVStandardExterior

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU BorrowAgreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)

abbrev ChildImage := Crypto.BlsFpSignBit.RISCV64.StandardCall.Image
abbrev childScope (base : Addr) (cpu : CPU) := Crypto.BlsFpSignBit.RISCV64.StandardCall.scope (signBase base) cpu

structure ChildPoint {base : Addr} (c : Invocation base) (upper : Bool) (actual : CPU) : Prop where
  pc : actual.pc = signBase base
  sp : actual.reg 2#5 = frameBase c.cpu
  input : actual.reg 10#5 = (coefficient c.cpu upper).base
  output : actual.reg 11#5 = (componentOutput c.cpu upper).base
  link : actual.reg 1#5 = base + (if upper then 50#64 else 40#64)
  images : ∀ r : ChildImage, loaded r.bytes (r.address (signBase base)) actual
  executable : ∀ r : ChildImage, actual.mem.canExec (r.address (signBase base)) (byteLength r.bytes + 2) = true
  permissions : ScopedPermissions (scope base c.cpu) actual.mem
  readInput : ∀ p, (coefficient c.cpu upper).Contains p → actual.mem.canRead p 1 = true
  readConstants : ∀ p, (constantPool base).Contains p → actual.mem.canRead p 1 = true
  readChildConstants : ∀ p, (childPool base).Contains p → actual.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion c.cpu).Contains p → actual.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion c.cpu).Contains p → actual.mem.canWrite p 1 = true
  canonical : (readLimbs actual.mem (coefficient c.cpu upper).base).value < modulus
  constants : readLimbs actual.mem (constantPool base).base = modulusWords
  inverse : actual.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  childConstants : readLimbs actual.mem (childPool base).base = modulusWords
  childInverse : actual.mem.read64 ((childPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

variable {base : Addr} {c : Invocation base} {upper : Bool} {actual : CPU}

theorem ChildPoint.stack_region (g : ChildPoint c upper actual) :
    Crypto.BlsFpSignBit.RISCV64.StandardCall.stackRegion actual = componentStack c.cpu := component_sp _ _ g.sp

theorem ChildPoint.input_region (g : ChildPoint c upper actual) :
    Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual = coefficient c.cpu upper := by
  rw [Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion, g.input]
  rfl

theorem ChildPoint.output_region (g : ChildPoint c upper actual) :
    Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual = componentOutput c.cpu upper := by
  rw [Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion, g.output]
  rfl

private theorem output_fits (upper : Bool) : 400 + (if upper then 8 else 0) + 8 ≤ 528 := by cases upper <;> decide

private theorem input_fits (upper : Bool) : (if upper then 48 else 0) + 48 ≤ 96 := by cases upper <;> decide

theorem ChildPoint.stack_valid (_ : ChildPoint c upper actual) : (componentStack c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by decide : 0 + 400 ≤ 528)

theorem ChildPoint.input_valid (_ : ChildPoint c upper actual) : (coefficient c.cpu upper).Valid :=
  regionSlice_valid _ _ _ c.inputValid (input_fits upper)

theorem ChildPoint.slot_valid (_ : ChildPoint c upper actual) : (componentOutput c.cpu upper).Valid :=
  regionSlice_valid _ _ _ c.stackValid (output_fits upper)

theorem ChildPoint.stack_inside (g : ChildPoint c upper actual) (p : Addr)
    (held : (Crypto.BlsFpSignBit.RISCV64.StandardCall.stackRegion actual).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [g.stack_region] at held
  exact regionSlice_inside _ _ _ c.stackValid (by decide : 0 + 400 ≤ 528) p held

theorem ChildPoint.slot_inside (g : ChildPoint c upper actual) (p : Addr)
    (held : (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [g.output_region] at held
  exact regionSlice_inside _ _ _ c.stackValid (output_fits upper) p held

theorem ChildPoint.input_inside (g : ChildPoint c upper actual) (p : Addr)
    (held : (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).Contains p) : (inputRegion c.cpu).Contains p := by
  rw [g.input_region] at held
  exact regionSlice_inside _ _ _ c.inputValid (input_fits upper) p held

theorem ChildPoint.stack_slot (g : ChildPoint c upper actual) :
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.stackRegion actual).Disjoint (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual) := by
  rw [g.stack_region, g.output_region]
  apply regionSlices_disjoint _ _ _ _ _ c.stackValid
  · cases upper <;> decide
  · exact output_fits upper

theorem ChildPoint.slot_input (g : ChildPoint c upper actual) :
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual).Disjoint (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual) := by
  rintro p ⟨slot, input⟩
  exact c.scopeSeparated p (.inr (.inr (.inl (g.input_inside p input)))) (.inr (g.slot_inside p slot))

theorem ChildPoint.shared_parent (g : ChildPoint c upper actual) (p : Addr) (h : (childScope base actual).shared p) :
    (scope base c.cpu).shared p := by
  rcases h with ⟨r, code⟩ | constant | child | ⟨input, _⟩
  · exact .inl ⟨.sign r, code⟩
  · exact .inr (.inl constant)
  · exact .inr (.inr (.inr child))
  · exact .inr (.inr (.inl (g.input_inside p input)))

theorem ChildPoint.exclusive_parent (g : ChildPoint c upper actual) (p : Addr)
    (h : (childScope base actual).exclusive p) : (stackRegion c.cpu).Contains p := by
  rcases h with output | stack
  · exact g.slot_inside p output
  · exact g.stack_inside p stack

theorem ChildPoint.separated (g : ChildPoint c upper actual) (p : Addr)
    (h : (childScope base actual).shared p) (exclusive : (childScope base actual).exclusive p) : False :=
  c.scopeSeparated p (g.shared_parent p h) (.inr (g.exclusive_parent p exclusive))

noncomputable def ChildPoint.view (_ : ChildPoint c upper actual) : CPU := confined (childScope base actual) actual

theorem ChildPoint.agrees (g : ChildPoint c upper actual) : BorrowAgreement (childScope base actual).protected g.view actual :=
  confined_agrees _ _

theorem ChildPoint.view_permissions (g : ChildPoint c upper actual) : ScopedPermissions (childScope base actual) g.view.mem := by
  apply confined_permissions
  intro p inside writable
  rcases inside with shared | exclusive
  · have own := g.permissions.write p writable
    exact False.elim (c.scopeSeparated p (g.shared_parent p shared) own)
  · exact exclusive

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
