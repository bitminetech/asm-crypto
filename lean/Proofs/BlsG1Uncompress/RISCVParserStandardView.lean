import Proofs.BlsG1Uncompress.RISCVParserBranchCall
import Proofs.BlsFpFromBytes.RISCVStandardInvocation
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (view)

theorem parser_scope_view (base : Addr) (actual : CPU) :
    Crypto.BlsFpFromBytes.StandardRISCV64.scope base
      (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual) =
      Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual := by
  simp only [Crypto.BlsFpFromBytes.StandardRISCV64.scope,
    Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion, Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion,
    Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion, Crypto.BlsFp6Mul.RISCV64.view_register]

theorem parser_view_scoped (base : Addr) (actual : CPU) :
    let child := view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual
    Crypto.HMACSHA256.RISCV64.ScopedPermissions
      (Crypto.BlsFpFromBytes.StandardRISCV64.scope base child) child.mem := by
  dsimp only
  rw [parser_scope_view, Crypto.BlsFp6Mul.RISCV64.view_mem]
  exact Crypto.BlsFp6Mul.RISCV64.restricted_scope _ _

theorem parser_view_loaded (base : Addr) (actual : CPU)
    (image : Crypto.BlsFpFromBytes.StandardRISCV64.Image)
    (loaded : Crypto.Poly1305.RISCV64.loaded image.bytes (image.address base) actual) :
    Crypto.Poly1305.RISCV64.loaded image.bytes (image.address base)
      (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual) := by
  simpa only [Crypto.Poly1305.RISCV64.loaded, Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFp6Mul.RISCV64.restricted_read8] using loaded

theorem parser_view_executable (base : Addr) (actual : CPU)
    (image : Crypto.BlsFpFromBytes.StandardRISCV64.Image)
    (valid : (Crypto.BlsFpFromBytes.StandardRISCV64.imageRegion base image).Valid)
    (executable : actual.mem.canExec (image.address base) (Crypto.Keccak256.byteLength image.bytes + 2) = true) :
    (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual).mem.canExec
      (image.address base) (Crypto.Keccak256.byteLength image.bytes + 2) = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_exec]
  · exact executable
  · intro i hi
    exact Or.inl (Or.inl ⟨image, Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ hi⟩)

theorem parser_view_read (base : Addr) (actual : CPU) (p : Addr)
    (held : (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual).protected p)
    (grant : actual.mem.canRead p 1 = true) :
    (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual).mem.canRead p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

theorem parser_view_write (base : Addr) (actual : CPU) (p : Addr)
    (held : (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual).exclusive p)
    (grant : actual.mem.canWrite p 1 = true) :
    (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual).mem.canWrite p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_write]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held


structure StandardParserCaller (base : Addr) (cpu : CPU) where
  pc : cpu.pc = base
  image : ∀ i : Crypto.BlsFpFromBytes.StandardRISCV64.Image, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address base) cpu
  imageValid : ∀ i : Crypto.BlsFpFromBytes.StandardRISCV64.Image, (Crypto.BlsFpFromBytes.StandardRISCV64.imageRegion base i).Valid
  executable : ∀ i : Crypto.BlsFpFromBytes.StandardRISCV64.Image, cpu.mem.canExec (i.address base) (Crypto.Keccak256.byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  radixAlign : (Crypto.BlsFpFromBytes.StandardRISCV64.radixRegion base).base.toNat % 8 = 0
  inputAlign : (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion cpu).base.toNat % 8 = 0
  parserAlign : (Crypto.BlsFpFromBytes.StandardRISCV64.parserRegion base).base.toNat % 8 = 0
  outputAlign : (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion cpu).base.toNat % 8 = 0
  constantAlign : (Crypto.BlsFpFromBytes.StandardRISCV64.constantRegion base).base.toNat % 8 = 0
  stackRoom : 240 ≤ (cpu.reg 2#5).toNat
  stackValid : (Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion cpu).Valid
  inputValid : (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion cpu).Valid
  radixValid : (Crypto.BlsFpFromBytes.StandardRISCV64.radixRegion base).Valid
  outputValid : (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion cpu).Valid
  parserValid : (Crypto.BlsFpFromBytes.StandardRISCV64.parserRegion base).Valid
  constantValid : (Crypto.BlsFpFromBytes.StandardRISCV64.constantRegion base).Valid
  stackInput : (Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion cpu).Disjoint (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion cpu)
  outputInput : (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion cpu).Disjoint (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion cpu)
  stackRadix : (Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion cpu).Disjoint (Crypto.BlsFpFromBytes.StandardRISCV64.radixRegion base)
  stackOutput : (Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion cpu).Disjoint (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion cpu)
  scopeSeparated : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu).shared p → ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu).exclusive p
  readInput : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  readParser : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.parserRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radix : (Crypto.BlsFpMul.RISCV64.readLimbs cpu.mem (Crypto.BlsFpFromBytes.StandardRISCV64.radixRegion base).base).value = Crypto.BlsFpFromBytes.radixSquared
  parser : Crypto.BlsFpMul.RISCV64.readLimbs cpu.mem (Crypto.BlsFpFromBytes.StandardRISCV64.parserRegion base).base = Crypto.BlsFpNeg.modulusWords
  constants : Crypto.BlsFpMul.RISCV64.readLimbs cpu.mem (Crypto.BlsFpFromBytes.StandardRISCV64.constantRegion base).base = Crypto.BlsFpNeg.modulusWords
  inverse : cpu.mem.read64 ((Crypto.BlsFpFromBytes.StandardRISCV64.constantRegion base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse


@[simp] theorem parser_input_region_view (base : Addr) (cpu : CPU) :
    Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu) cpu) = Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion cpu := by
  simp only [Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion, Crypto.BlsFp6Mul.RISCV64.view_register]
@[simp] theorem parser_output_region_view (base : Addr) (cpu : CPU) :
    Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu) cpu) = Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion cpu := by
  simp only [Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion, Crypto.BlsFp6Mul.RISCV64.view_register]
@[simp] theorem parser_stack_region_view (base : Addr) (cpu : CPU) :
    Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu) cpu) = Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion cpu := by
  simp only [Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion, Crypto.BlsFp6Mul.RISCV64.view_register]

/-- Construct the parser invocation with permissions restricted to its own scope. -/
noncomputable def parserChild {base : Addr} {cpu : CPU} (h : StandardParserCaller base cpu) :
    Crypto.BlsFpFromBytes.StandardRISCV64.Invocation base where
  cpu := view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu) cpu
  pc := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_pc] using h.pc
  image := fun i => parser_view_loaded base cpu i (h.image i)
  imageValid := h.imageValid
  executable := fun i => parser_view_executable base cpu i (h.imageValid i) (h.executable i)
  codeAlign := h.codeAlign
  multiplyAlign := h.multiplyAlign
  stackAlign := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using h.stackAlign
  returnAlign := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using h.returnAlign
  radixAlign := h.radixAlign
  inputAlign := by simpa only [parser_input_region_view] using h.inputAlign
  parserAlign := h.parserAlign
  outputAlign := by simpa only [parser_output_region_view] using h.outputAlign
  constantAlign := h.constantAlign
  stackRoom := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using h.stackRoom
  stackValid := by simpa only [parser_stack_region_view] using h.stackValid
  inputValid := by simpa only [parser_input_region_view] using h.inputValid
  radixValid := h.radixValid
  parserValid := h.parserValid
  outputValid := by simpa only [parser_output_region_view] using h.outputValid
  constantValid := h.constantValid
  stackInput := by simpa only [parser_stack_region_view, parser_input_region_view] using h.stackInput
  outputInput := by simpa only [parser_output_region_view, parser_input_region_view] using h.outputInput
  stackRadix := by simpa only [parser_stack_region_view] using h.stackRadix
  stackOutput := by simpa only [parser_stack_region_view, parser_output_region_view] using h.stackOutput
  scopeSeparated := by simpa only [parser_scope_view] using h.scopeSeparated
  readInput := by
    intro p hit
    rw [parser_input_region_view] at hit
    exact parser_view_read base cpu p (.inl (.inr (.inr (.inr (.inr hit))))) (h.readInput p hit)
  readRadix := by
    intro p hit
    exact parser_view_read base cpu p (.inl (.inr (.inr (.inl hit)))) (h.readRadix p hit)
  readConstants := by
    intro p hit
    exact parser_view_read base cpu p (.inl (.inr (.inl hit))) (h.readConstants p hit)
  readParser := by
    intro p hit
    exact parser_view_read base cpu p (.inl (.inr (.inr (.inr (.inl hit))))) (h.readParser p hit)
  readStack := by
    intro p hit
    rw [parser_stack_region_view] at hit
    exact parser_view_read base cpu p (.inr (.inr hit)) (h.readStack p hit)
  writeStack := by
    intro p hit
    rw [parser_stack_region_view] at hit
    exact parser_view_write base cpu p (.inr hit) (h.writeStack p hit)
  writeOutput := by
    intro p hit
    rw [parser_output_region_view] at hit
    exact parser_view_write base cpu p (.inl hit) (h.writeOutput p hit)
  radix := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFpMul.RISCV64.readLimbs,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.radix
  parser := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFpMul.RISCV64.readLimbs,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.parser
  constants := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFpMul.RISCV64.readLimbs,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.constants
  inverse := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inverse
  permissionScope := parser_view_scoped base cpu

theorem parserChild_seen {base : Addr} {cpu : CPU} (h : StandardParserCaller base cpu) :
    (parserChild h).cpu = view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (parserChild h).cpu) cpu := by
  change view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu) cpu =
    view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base cpu) cpu)) cpu
  rw [parser_scope_view]


end Crypto.BlsG1Uncompress.RISCV64
