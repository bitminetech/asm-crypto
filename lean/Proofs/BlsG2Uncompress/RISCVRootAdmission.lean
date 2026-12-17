import Proofs.BlsG2Uncompress.RISCVAddLink
import Proofs.BlsFp2Sqrt.RISCV64Equal
import Proofs.BlsG2Uncompress.ARMRootAdmission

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


open Crypto.Baseline (Region)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp2Sqrt.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure RootPlacement (base : Addr) (cpu : CPU) : Prop where
  encoded : ∀ i, Loaded (codeBytes i) (codeBase base i) cpu.mem
  placed : ∀ i, ChunkCodePlacement (codeBytes i) (codeBase base i) cpu.mem
  alignedCode : ∀ i, (codeBase base i).toNat % 2 = 0
  alignedReturn : (cpu.reg 1).toNat % 2 = 0
  stackAvailable : 1424 ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackRAM : RAMWindow (frame cpu).base 1424
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  exponent : Window (exponentArea base)
  half : Window (halfArea base)
  inverseLiteral : Window (inverseExponent base)
  one : Window (oneArea base)
  direct : Window (directPool base)
  pool : Window (poolArea base)
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constants base p → cpu.mem.canRead p 1 = true
  exponentValue : (readLimbs cpu.mem (exponentArea base).base).value = BlsFpSqrt.exponent
  halfValue : (readLimbs cpu.mem (halfArea base).base).value = BlsFp6Mul.fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  inversePower : (readLimbs cpu.mem (inverseExponent base).base).value = modulus - 2
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = BlsFpPow.montgomeryOne
  directModulus : readLimbs cpu.mem (directPool base).base = modulusWords
  modulusValue : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseValue : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  frozen : ∀ p, constants base p → ((cpu.mem.perm p).w && !(cpu.mem.perm p).x) = false

theorem RootPlacement.keep (h : RootPlacement base s) (stable : Stable s t)
    (r : Region) (valid : Window r) (fits : 48 ≤ r.bytes)
    (literal : ∀ p, r.Contains p → constants base p) :
    readLimbs t.mem r.base = readLimbs s.mem r.base := by
  apply stable.readonly_limbs
  intro i hi
  exact h.frozen _ (literal _ (caller_region_contains_offset _ valid.extent _ (by omega)))

theorem RootPlacement.advance (h : RootPlacement base s) (stable : Stable s t)
    (sp : t.reg 2 = s.reg 2) (link : t.reg 1 = s.reg 1)
    (src : t.reg 10 = s.reg 10) (dst : t.reg 11 = s.reg 11) :
    RootPlacement base t := by
  have input : inputArea t = inputArea s := by simp only [inputArea, src]
  have output : outputArea t = outputArea s := by simp only [outputArea, dst]
  have stack : frame t = frame s := by simp only [frame, sp]
  have footprint : scope base t = scope base s := by simp only [scope, stack, input, output]
  have keep := h.keep stable
  refine {
    encoded := ?_, placed := ?_, alignedCode := h.alignedCode
    alignedReturn := by rw [link]; exact h.alignedReturn
    stackAvailable := by rw [sp]; exact h.stackAvailable
    stackAligned := by rw [sp]; exact h.stackAligned
    stackRAM := by rw [stack]; exact h.stackRAM
    input := input.symm ▸ h.input
    output := output.symm ▸ h.output
    exponent := h.exponent, half := h.half, inverseLiteral := h.inverseLiteral
    one := h.one, direct := h.direct, pool := h.pool
    outputInput := by rw [output, input]; exact h.outputInput
    stackInput := by rw [stack, input]; exact h.stackInput
    stackOutput := by rw [stack, output]; exact h.stackOutput
    separated := by rw [footprint]; exact h.separated
    readInput := by rw [input]; exact fun p hit => stable.keeps_read p _ (h.readInput p hit)
    writeOutput := by rw [output]; exact fun p hit => stable.keeps_write p _ (h.writeOutput p hit)
    readStack := by rw [stack]; exact fun p hit => stable.keeps_read p _ (h.readStack p hit)
    writeStack := by rw [stack]; exact fun p hit => stable.keeps_write p _ (h.writeStack p hit)
    readConstants := fun p hit => stable.keeps_read p _ (h.readConstants p hit)
    frozen := by rw [stable.permissions]; exact h.frozen
    exponentValue := by rw [keep _ h.exponent (by exact Nat.le_refl _) (fun _ hp => .inl hp)]; exact h.exponentValue
    halfValue := by rw [keep _ h.half (by exact Nat.le_refl _) (fun _ hp => .inr (.inl hp))]; exact h.halfValue
    inversePower := by rw [keep _ h.inverseLiteral (by exact Nat.le_refl _) (fun _ hp => .inr (.inr (.inl hp)))]; exact h.inversePower
    oneValue := by rw [keep _ h.one (by exact Nat.le_refl _) (fun _ hp => .inr (.inr (.inr (.inl hp))))]; exact h.oneValue
    directModulus := keep _ h.direct (Nat.le_refl _) (fun _ hp => .inr (.inr (.inr (.inr (.inr hp))))) |>.trans h.directModulus
    modulusValue := keep _ h.pool (by change 48 ≤ 56; decide) (fun _ hp => .inr (.inr (.inr (.inr (.inl hp))))) |>.trans h.modulusValue
    inverseValue := ?_ }
  · intro i
    exact (stable.keeps_executable_image (bytes := codeBytes i) (imageBase := codeBase base i)
      (h.encoded i) (h.placed i).executable).1
  · intro i
    exact ⟨(h.placed i).window, stable.keeps_exec _ _ (h.placed i).executable, (h.placed i).packed⟩
  · rw [← h.inverseValue]
    apply stable.readonly_word
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.frozen _ (.inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ h.pool.extent _
      (by change 48 + i.val < 56; omega)))))))

theorem RootPlacement.resources (h : RootPlacement base s) (stable : Stable s t) (pc : t.pc = base)
    (sp : t.reg 2 = s.reg 2) (link : t.reg 1 = s.reg 1)
    (src : t.reg 10 = s.reg 10) (dst : t.reg 11 = s.reg 11)
    (valid : (readFp2 t.mem (t.reg 10#5)).canonical) :
    ∃ c : Resources base, c.cpu = t := by
  have a := h.advance stable sp link src dst
  refine ⟨{
    cpu := t, pc := pc
    encoded := a.encoded
    placed := a.placed
    alignedCode := a.alignedCode
    alignedReturn := a.alignedReturn
    stackAvailable := a.stackAvailable
    stackAligned := a.stackAligned
    stackRAM := a.stackRAM
    input := a.input
    output := a.output
    exponent := a.exponent
    half := a.half
    inverseLiteral := a.inverseLiteral
    one := a.one
    direct := a.direct
    pool := a.pool
    outputInput := a.outputInput
    stackInput := a.stackInput
    stackOutput := a.stackOutput
    separated := a.separated
    readInput := a.readInput
    writeOutput := fun _ => a.writeOutput
    readStack := a.readStack
    writeStack := a.writeStack
    readConstants := a.readConstants
    exponentValue := a.exponentValue
    halfValue := a.halfValue
    inversePower := a.inversePower
    oneValue := a.oneValue
    directModulus := a.directModulus
    modulusValue := a.modulusValue
    inverseValue := a.inverseValue
    canonicalInput := valid }, rfl⟩

#print axioms RootPlacement.keep
#print axioms RootPlacement.advance
#print axioms RootPlacement.resources

end Crypto.BlsG2Uncompress.RISCV64
