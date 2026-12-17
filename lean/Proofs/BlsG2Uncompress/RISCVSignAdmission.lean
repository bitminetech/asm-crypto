import Proofs.BlsG2Uncompress.RISCVSignView

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2SignBit.RISCV64.StandardCall
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure SignPlacement (base : Addr) (cpu : CPU) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantPool base).base.toNat % 8 = 0
  childConstantsAlign : (childPool base).base.toNat % 8 = 0
  stackRoom : 528 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantPool base).Valid
  childConstantsValid : (childPool base).Valid
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readChildConstants : ∀ p, (childPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constants : readLimbs cpu.mem (constantPool base).base = modulusWords
  inverse : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  childConstants : readLimbs cpu.mem (childPool base).base = modulusWords
  childInverse : cpu.mem.read64 ((childPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  frozen : ∀ i < 56, let p := cpu.mem.perm ((constantPool base).base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false
  childFrozen : ∀ i < 56, let p := cpu.mem.perm ((childPool base).base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

theorem Stable.readonly_extra (h : Stable s t) (a : Addr)
    (fixed : ∀ i < 56, let p := s.mem.perm (a + BitVec.ofNat 64 i); (p.w && !p.x) = false) :
    t.mem.read64 (a + 48#64) = s.mem.read64 (a + 48#64) := by
  apply h.readonly_word
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact fixed _ (by omega)

theorem SignPlacement.advance (h : SignPlacement base s) (stable : Stable s t)
    (sp : t.reg 2#5 = s.reg 2#5) (link : t.reg 1#5 = s.reg 1#5)
    (src : t.reg 10#5 = s.reg 10#5) (dst : t.reg 11#5 = s.reg 11#5) :
    SignPlacement base t := by
  have input : inputRegion t = inputRegion s := by simp only [inputRegion, src]
  have output : outputRegion t = outputRegion s := by simp only [outputRegion, dst]
  have stack : stackRegion t = stackRegion s := by simp only [stackRegion, sp]
  have footprint : scope base t = scope base s := by simp only [scope, stack, input, output]
  refine {
    images := fun r => (stable.keeps_executable_image (h.images r) (h.executable r)).1
    imageValid := h.imageValid
    executable := fun r => stable.keeps_exec _ _ (h.executable r)
    imageAlign := h.imageAlign
    stackAlign := by rw [sp]; exact h.stackAlign
    returnAlign := by rw [link]; exact h.returnAlign
    outputAlign := by rw [output]; exact h.outputAlign
    inputAlign := by rw [input]; exact h.inputAlign
    constantsAlign := h.constantsAlign
    childConstantsAlign := h.childConstantsAlign
    stackRoom := by rw [sp]; exact h.stackRoom
    stackValid := stack.symm ▸ h.stackValid
    inputValid := input.symm ▸ h.inputValid
    outputValid := output.symm ▸ h.outputValid
    constantsValid := h.constantsValid
    childConstantsValid := h.childConstantsValid
    stackOutput := by rw [stack, output]; exact h.stackOutput
    scopeSeparated := by rw [footprint]; exact h.scopeSeparated
    readInput := by rw [input]; exact fun p hit => stable.keeps_read p _ (h.readInput p hit)
    readConstants := fun p hit => stable.keeps_read p _ (h.readConstants p hit)
    readChildConstants := fun p hit => stable.keeps_read p _ (h.readChildConstants p hit)
    readStack := by rw [stack]; exact fun p hit => stable.keeps_read p _ (h.readStack p hit)
    writeStack := by rw [stack]; exact fun p hit => stable.keeps_write p _ (h.writeStack p hit)
    writeOutput := by rw [output]; exact fun p hit => stable.keeps_write p _ (h.writeOutput p hit)
    frozen := by rw [stable.permissions]; exact h.frozen
    childFrozen := by rw [stable.permissions]; exact h.childFrozen
    constants := (stable.readonly_limbs _ (fun i hi => h.frozen i (by omega))).trans h.constants
    inverse := (stable.readonly_extra _ h.frozen).trans h.inverse
    childConstants := (stable.readonly_limbs _ (fun i hi => h.childFrozen i (by omega))).trans h.childConstants
    childInverse := (stable.readonly_extra _ h.childFrozen).trans h.childInverse }

theorem SignPlacement.resources (h : SignPlacement base s) (stable : Stable s t)
    (pc : t.pc = base) (sp : t.reg 2#5 = s.reg 2#5) (link : t.reg 1#5 = s.reg 1#5)
    (src : t.reg 10#5 = s.reg 10#5) (dst : t.reg 11#5 = s.reg 11#5)
    (ok : (readFp2 t.mem (t.reg 10#5)).canonical) :
    ∃ c : AmbientInvocation base, c.cpu = t := by
  have a := h.advance stable sp link src dst
  refine ⟨{
    cpu := t, pc := pc
    images := a.images
    imageValid := a.imageValid
    executable := a.executable
    imageAlign := a.imageAlign
    stackAlign := a.stackAlign
    returnAlign := a.returnAlign
    outputAlign := a.outputAlign
    inputAlign := a.inputAlign
    constantsAlign := a.constantsAlign
    childConstantsAlign := a.childConstantsAlign
    stackRoom := a.stackRoom
    stackValid := a.stackValid
    inputValid := a.inputValid
    outputValid := a.outputValid
    constantsValid := a.constantsValid
    childConstantsValid := a.childConstantsValid
    stackOutput := a.stackOutput
    scopeSeparated := a.scopeSeparated
    readInput := a.readInput
    readConstants := a.readConstants
    readChildConstants := a.readChildConstants
    readStack := a.readStack
    writeStack := a.writeStack
    writeOutput := a.writeOutput
    constants := a.constants
    inverse := a.inverse
    childConstants := a.childConstants
    childInverse := a.childInverse
    lowCanonical := ?_
    highCanonical := ?_ }, rfl⟩
  · change (readLimbs t.mem (t.reg 10#5 + 0#64)).value < _
    rw [BitVec.add_zero]; exact ok.1
  · exact ok.2

#print axioms Stable.readonly_extra
#print axioms SignPlacement.advance
#print axioms SignPlacement.resources

end Crypto.BlsG2Uncompress.RISCV64
