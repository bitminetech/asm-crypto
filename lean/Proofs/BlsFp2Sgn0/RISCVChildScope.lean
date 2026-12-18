import Proofs.BlsFp2Sgn0.RISCVResources
import Proofs.BlsFp2SignBit.RISCVStandardBorrow

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU BorrowAgreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpCanonical.RISCV64 (frameBase)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (confined confined_agrees confined_permissions)

abbrev ChildImage := Crypto.BlsFpCanonical.RISCV64.StandardCall.Image
abbrev childScope (base : Addr) (cpu : CPU) := Crypto.BlsFpCanonical.RISCV64.StandardCall.scope (canonicalBase base) cpu

structure ChildPoint {base : Addr} (c : Invocation base) (upper : Bool) (actual : CPU) : Prop where
  pc : actual.pc = canonicalBase base
  sp : actual.reg 2#5 = frameBase c.cpu
  input : actual.reg 10#5 = (coefficient c.cpu upper).base
  output : actual.reg 11#5 = (scratch c.cpu).base
  link : actual.reg 1#5 = base + (if upper then 82#64 else 40#64)
  images : ∀ r : ChildImage, loaded r.bytes (r.address (canonicalBase base)) actual
  executable : ∀ r : ChildImage, actual.mem.canExec (r.address (canonicalBase base)) (byteLength r.bytes + 2) = true
  permissions : ScopedPermissions (scope base c.cpu) actual.mem
  readInput : ∀ p, (coefficient c.cpu upper).Contains p → actual.mem.canRead p 1 = true
  readConstants : ∀ p, (constantPool base).Contains p → actual.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion c.cpu).Contains p → actual.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion c.cpu).Contains p → actual.mem.canWrite p 1 = true
  canonical : (readLimbs actual.mem (coefficient c.cpu upper).base).value < modulus
  constants : readLimbs actual.mem (constantPool base).base = modulusWords
  inverse : actual.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

variable {base : Addr} {c : Invocation base} {upper : Bool} {actual : CPU}

theorem ChildPoint.stack_region (g : ChildPoint c upper actual) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion actual = componentStack c.cpu := component_sp _ _ g.sp

theorem ChildPoint.input_region (g : ChildPoint c upper actual) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual = coefficient c.cpu upper := by
  rw [Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion, g.input]
  rfl

theorem ChildPoint.output_region (g : ChildPoint c upper actual) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual = scratch c.cpu := by
  rw [Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion, g.output]
  rfl

private theorem output_fits : 240 + 48 ≤ 400 := by decide

private theorem input_fits (upper : Bool) : (if upper then 48 else 0) + 48 ≤ 96 := by cases upper <;> decide

theorem ChildPoint.stack_valid (_ : ChildPoint c upper actual) : (componentStack c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by decide : 0 + 240 ≤ 400)

theorem ChildPoint.input_valid (_ : ChildPoint c upper actual) : (coefficient c.cpu upper).Valid :=
  regionSlice_valid _ _ _ c.inputValid (input_fits upper)

theorem ChildPoint.slot_valid (_ : ChildPoint c upper actual) : (scratch c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid output_fits

theorem ChildPoint.stack_inside (g : ChildPoint c upper actual) (p : Addr)
    (held : (Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion actual).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [g.stack_region] at held
  exact regionSlice_inside _ _ _ c.stackValid (by decide : 0 + 240 ≤ 400) p held

theorem ChildPoint.slot_inside (g : ChildPoint c upper actual) (p : Addr)
    (held : (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [g.output_region] at held
  exact regionSlice_inside _ _ _ c.stackValid output_fits p held

theorem ChildPoint.input_inside (g : ChildPoint c upper actual) (p : Addr)
    (held : (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual).Contains p) : (inputRegion c.cpu).Contains p := by
  rw [g.input_region] at held
  exact regionSlice_inside _ _ _ c.inputValid (input_fits upper) p held

theorem ChildPoint.stack_slot (g : ChildPoint c upper actual) :
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion actual).Disjoint (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual) := by
  rw [g.stack_region, g.output_region]
  apply regionSlices_disjoint _ _ _ _ _ c.stackValid
  · decide
  · exact output_fits

theorem ChildPoint.slot_input (g : ChildPoint c upper actual) :
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual).Disjoint (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual) := by
  rintro p ⟨slot, input⟩
  exact c.scopeSeparated p (.inr (.inr (g.input_inside p input))) (.inr (g.slot_inside p slot))

theorem ChildPoint.shared_parent (g : ChildPoint c upper actual) (p : Addr) (h : (childScope base actual).shared p) :
    (scope base c.cpu).shared p := by
  rcases h with ⟨r, code⟩ | constant | ⟨input, _⟩
  · exact .inl ⟨.canonical r, code⟩
  · exact .inr (.inl constant)
  · exact .inr (.inr (g.input_inside p input))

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

end Crypto.BlsFp2Sgn0.RISCV64
