import Proofs.BlsG1Uncompress.RISCVSignStandardRestore
import Proofs.BlsFp6Mul.RISCVViewReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpSignBit.RISCV64.StandardCall
open Crypto.BlsFp6Mul.RISCV64 (view)

structure StandardSignCaller (base : Addr) (cpu : CPU) where
  pc : cpu.pc = base
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  childConstantsAlign : (childConstantsRegion base).base.toNat % 8 = 0
  stackRoom : 400 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  childConstantsValid : (childConstantsRegion base).Valid
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readChildConstants : ∀ p, (childConstantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  inputCanonical : (readLimbs cpu.mem (inputRegion cpu).base).value < modulus
  constants : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantsRegion base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  childConstants : readLimbs cpu.mem (childConstantsRegion base).base = modulusWords
  childInverse : cpu.mem.read64 ((childConstantsRegion base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

@[simp] theorem sign_view_regions (base : Addr) (cpu : CPU) :
    inputRegion (view (scope base cpu) cpu) = inputRegion cpu ∧
    outputRegion (view (scope base cpu) cpu) = outputRegion cpu ∧
    stackRegion (view (scope base cpu) cpu) = stackRegion cpu := by
  simp only [inputRegion, outputRegion, stackRegion, Crypto.BlsFp6Mul.RISCV64.view_register, and_self]

theorem sign_scope_view (base : Addr) (cpu : CPU) : scope base (view (scope base cpu) cpu) = scope base cpu := by
  simp only [scope, inputRegion, outputRegion, stackRegion, Crypto.BlsFp6Mul.RISCV64.view_register]

theorem sign_view_read (base : Addr) (cpu : CPU) (p : Addr)
    (held : (scope base cpu).protected p) (grant : cpu.mem.canRead p 1 = true) :
    (view (scope base cpu) cpu).mem.canRead p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

theorem sign_view_write (base : Addr) (cpu : CPU) (p : Addr)
    (held : (scope base cpu).exclusive p) (grant : cpu.mem.canWrite p 1 = true) :
    (view (scope base cpu) cpu).mem.canWrite p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_write]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

noncomputable def signChild {base : Addr} {cpu : CPU} (h : StandardSignCaller base cpu) :
    Crypto.BlsFpSignBit.RISCV64.StandardCall.Invocation base := by
  let inner := view (scope base cpu) cpu
  have regions := sign_view_regions base cpu
  refine {
    cpu := inner
    pc := ?_
    images := ?_
    imageValid := h.imageValid
    executable := ?_
    imageAlign := h.imageAlign
    stackAlign := ?_
    returnAlign := ?_
    outputAlign := ?_
    inputAlign := ?_
    constantsAlign := h.constantsAlign
    childConstantsAlign := h.childConstantsAlign
    stackRoom := ?_
    stackValid := ?_
    inputValid := ?_
    outputValid := ?_
    constantsValid := h.constantsValid
    childConstantsValid := h.childConstantsValid
    stackInput := ?_
    stackOutput := ?_
    outputInput := ?_
    scopeSeparated := ?_
    readChildConstants := ?_
    readInput := ?_
    readConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    inputCanonical := ?_
    constants := ?_
    inverse := ?_
    childConstants := ?_
    childInverse := ?_
    permissions := ?_ }
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_pc] using h.pc
  · intro i; simpa only [inner, Crypto.Poly1305.RISCV64.loaded, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using h.images i
  · intro i
    dsimp only [inner]
    rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_exec]
    · exact h.executable i
    · intro j fits
      exact .inl (.inl ⟨i, Crypto.ARM64.Imported.caller_region_contains_offset _ (h.imageValid i) j fits⟩)
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.stackAlign
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.returnAlign
  · simpa only [inner, regions.2.1] using h.outputAlign
  · simpa only [inner, regions.1] using h.inputAlign
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.stackRoom
  · simpa only [inner, regions.2.2] using h.stackValid
  · simpa only [inner, regions.1] using h.inputValid
  · simpa only [inner, regions.2.1] using h.outputValid
  · simpa only [inner, regions.1, regions.2.2] using h.stackInput
  · simpa only [inner, regions.2.1, regions.2.2] using h.stackOutput
  · simpa only [inner, regions.1, regions.2.1] using h.outputInput
  · simpa only [inner, sign_scope_view] using h.scopeSeparated
  · intro p hit; exact sign_view_read base cpu p (.inl (.inr (.inr (.inl hit)))) (h.readChildConstants p hit)
  · intro p hit
    rw [regions.1] at hit
    by_cases out : (outputRegion cpu).Contains p
    · exact sign_view_read base cpu p (.inr (.inl out)) (h.readInput p hit)
    · exact sign_view_read base cpu p (.inl (.inr (.inr (.inr ⟨hit, out⟩)))) (h.readInput p hit)
  · intro p hit; exact sign_view_read base cpu p (.inl (.inr (.inl hit))) (h.readConstants p hit)
  · intro p hit; rw [regions.2.2] at hit; exact sign_view_read base cpu p (.inr (.inr hit)) (h.readStack p hit)
  · intro p hit; rw [regions.2.2] at hit; exact sign_view_write base cpu p (.inr hit) (h.writeStack p hit)
  · intro p hit; rw [regions.2.1] at hit; exact sign_view_write base cpu p (.inl hit) (h.writeOutput p hit)
  · simpa only [inner, regions.1, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inputCanonical
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.constants
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inverse
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.childConstants
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.childInverse
  · change Crypto.HMACSHA256.RISCV64.ScopedPermissions (scope base inner) inner.mem
    dsimp only [inner]
    rw [sign_scope_view, Crypto.BlsFp6Mul.RISCV64.view_mem]
    exact Crypto.BlsFp6Mul.RISCV64.restricted_scope _ _

theorem signChild_seen {base : Addr} {cpu : CPU} (h : StandardSignCaller base cpu) :
    (signChild h).cpu = view (scope base (signChild h).cpu) cpu := by
  change view (scope base cpu) cpu = view (scope base (view (scope base cpu) cpu)) cpu
  rw [sign_scope_view]

end Crypto.BlsG1Uncompress.RISCV64
