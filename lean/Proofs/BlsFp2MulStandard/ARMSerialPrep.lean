import Proofs.BlsFp2MulStandard.ARMEnter
import Proofs.BlsFp2MulStandard.ARMOutput


namespace Crypto.BlsFp2MulStandard.ARM64

open Image
open Crypto.BlsFp2Mul.ARM64 (wordRegion entered enterFrame allocated workRegion coefficient
  readWords ReadWords WriteWords readWords_of_cells stackWords block_straight PreparedProducts)
open Crypto.Poly1305.ARM64 (localInstruction sequential)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)

def prepare := Crypto.BlsFp2Mul.ARM64.enterFrame ++ preparesProducts

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem prepare_linear :
    prepare.all localInstruction = true ∧ prepare.all sequential = true ∧ prepare.length = 509 := by
  decide +kernel

private theorem prepareKeepsDestination :
    prepare.all (preservesRegisters (fun n => decide (n = 2))) = true := by decide +kernel

def initialTerms (s : Arm64.State) := runDecoded prepare s

structure BeforeOutputs {base : Address} (c : Invocation base) (ready : Arm64.State) : Prop where
  loans : OutputBoundary ready
  first : pack (stackWords ready 0) =
    pack (readWords c.cpu.mem (left c.cpu).base 6) * pack (readWords c.cpu.mem (right c.cpu).base 6)
  second : pack (stackWords ready 96) =
    pack (readWords c.cpu.mem ((left c.cpu).base + 48#64) 6) * pack (readWords c.cpu.mem ((right c.cpu).base + 48#64) 6)
  cross : pack (stackWords ready 192) =
    (pack (readWords c.cpu.mem (left c.cpu).base 6) + pack (readWords c.cpu.mem ((left c.cpu).base + 48#64) 6)) *
    (pack (readWords c.cpu.mem (right c.cpu).base 6) + pack (readWords c.cpu.mem ((right c.cpu).base + 48#64) 6))
  prologueFrame : ∀ p, ¬ (workRegion ready).Contains p → ready.mem.cells p = (entered c.cpu).mem.cells p
  outside : ∀ p, ¬ (stackRegion c.cpu).Contains p → ready.mem.cells p = c.cpu.mem.cells p
  output : ready.readReg64 .x2 = c.cpu.readReg64 .x2
  stack : ready.sp = allocated c.cpu
  link : ready.readReg64 .lr = c.cpu.readReg64 .lr

theorem prepare_stages {base : Address} (c : Invocation base) :
    initialTerms c.cpu = runDecoded preparesProducts (entered c.cpu) := by
  simp only [initialTerms, prepare, preparesProducts, run_append, enter_call c]

attribute [local irreducible] runDecoded

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem before_outputs {base : Address} (c : Invocation base) :
    BeforeOutputs c (initialTerms c.cpu) := by
  let ready := initialTerms c.cpu
  let a0 := pack (readWords c.cpu.mem (left c.cpu).base 6)
  let a1 := pack (readWords c.cpu.mem ((left c.cpu).base + 48#64) 6)
  let b0 := pack (readWords c.cpu.mem (right c.cpu).base 6)
  let b1 := pack (readWords c.cpu.mem ((right c.cpu).base + 48#64) 6)
  have pA0 : pack (coefficient (entered c.cpu).mem ((entered c.cpu).readReg64 .x0) 0) = a0 := by
    rw [left_preserved]
    simp [coefficient, a0]
  have pA1 : pack (coefficient (entered c.cpu).mem ((entered c.cpu).readReg64 .x0) 1) = a1 := by
    rw [left_preserved]
    rfl
  have pB0 : pack (coefficient (entered c.cpu).mem ((entered c.cpu).readReg64 .x1) 0) = b0 := by
    rw [right_preserved]
    simp [coefficient, b0]
  have pB1 : pack (coefficient (entered c.cpu).mem ((entered c.cpu).readReg64 .x1) 1) = b1 := by
    rw [right_preserved]
    rfl
  have part : PreparedProducts (entered c.cpu) ready a0 a1 b0 b1 := by
    change PreparedProducts (entered c.cpu) (initialTerms c.cpu) a0 a1 b0 b1
    rw [prepare_stages c]
    exact prepare_products _ (input_boundary c) _ _ _ _ pA0 pA1 pB0 pB1
      c.leftLow c.leftHigh c.rightLow c.rightHigh
  have stack : ready.sp = allocated c.cpu := part.stack
  have load : ready.readReg64 .x2 = c.cpu.readReg64 .x2 :=
    (decoded_register_frame _ prepare c.cpu prepareKeepsDestination).regs 2 rfl
  have back : ready.readReg64 .lr = c.cpu.readReg64 .lr := part.link
  have status : ready.status = .Running := part.status.trans c.running
  have footprint : workRegion ready = workRegion (entered c.cpu) := by
    unfold workRegion
    rw [stack]
    rfl
  have frame p (hp : ¬(workRegion ready).Contains p) :
      ready.mem.cells p = (entered c.cpu).mem.cells p := by
    rw [footprint] at hp
    exact part.frame _ hp
  have outside p (hp : ¬ (stackRegion c.cpu).Contains p) : ready.mem.cells p = c.cpu.mem.cells p :=
    (part.frame _ (fun hit => hp (work_in_stack c _ hit))).trans (entered_frame c p hp)
  have pc : ready.pc = base + BitVec.ofNat 64 (4*509) := by
    have alive : (runDecoded prepare c.cpu).status = .Running := status
    have delta := block_straight prepare c.cpu prepare_linear.1 prepare_linear.2.1 alive
    rw [c.pc, prepare_linear.2.2] at delta
    exact delta
  have tableAddr : modulusAddress ready = (constants base).base := by
    rw [modulusAddress, pc, BitVec.add_assoc]
    rfl
  have squaredAddr : squareAddress ready = (squared base).base := by
    rw [squareAddress, pc, BitVec.add_assoc]
    rfl
  have extract (r : Region) (valid : r.Valid) (span : (stackRegion c.cpu).Disjoint r)
      (input : ∀ p, r.Contains p → c.cpu.mem.canRead p 1 = true) (n : Nat)
      (fits : 8*n ≤ r.bytes) :
      ReadWords ready.mem r.base n := by
    intro i hi
    apply caller_region_read ready.mem r valid _ (8*i) 8 (by omega)
    intro p atRegion
    have old := input p atRegion
    have cell := outside p (fun inStack => span _ ⟨inStack, atRegion⟩)
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree, Arm64.Memory.perm, cell] using old
  have same (r : Region) (valid : r.Valid) (span : (stackRegion c.cpu).Disjoint r) (n : Nat) (p : Word)
      (fits : 8*n ≤ r.bytes) (atBase : p = r.base) :
      readWords ready.mem p n = readWords c.cpu.mem p n := by
    subst p
    have sub : (wordRegion r.base n).Valid := by
      have extent : r.base.toNat + r.bytes ≤ 2^64 := valid
      change r.base.toNat + 8*n ≤ 2^64
      omega
    apply readWords_of_cells _ _ sub
    intro p hp
    apply outside _ (fun together => span _ ⟨together, ?_⟩)
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 8*n at hp
    exact ⟨hp.1, by omega⟩
  have resultAddr : resultRegion ready = result c.cpu := by
    simp only [resultRegion, result, load]
  have workSubset p (hp : (workRegion ready).Contains p) : (stackRegion c.cpu).Contains p :=
    work_in_stack c p (footprint ▸ hp)
  have grants : WriteWords ready.mem (ready.readReg64 .x2) 12 := by
    rw [load]
    intro i hi
    apply caller_region_write ready.mem (result c.cpu) c.resultValid _ (8*i) 8 (by change _ ≤ 96; omega)
    intro p inOutput
    have old := c.writeOutput p inOutput
    have h := outside p (fun inStack => c.stackOutput _ ⟨inStack, inOutput⟩)
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, h] using old
  refine ⟨?_, by simpa [stackWords] using part.first, part.second, part.cross, frame, outside, load, stack, back⟩
  refine ⟨status, stack ▸ c.stackAlignment, footprint.symm ▸ (input_boundary c).scratch,
    resultAddr.symm ▸ c.resultValid, ?_, grants, part.readScratch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ⟨inWork, inResult⟩
    exact c.stackOutput _ ⟨workSubset _ inWork, resultAddr ▸ inResult⟩
  · rw [tableAddr]
    exact extract _ c.constantsValid c.stackConstant c.readPool 7 (by change _ ≤ 56; decide)
  · rw [tableAddr, same _ c.constantsValid c.stackConstant 6 _ (by change _ ≤ 56; decide) rfl]
    exact c.modulusValue
  · rw [tableAddr, ← c.inverseValue]
    apply read64_eq_of_cells
    intro k
    apply outside _ (fun hit => c.stackConstant _ ⟨hit, ?_⟩)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.constantsValid _ (by change 48+k.val < 56; have := k.isLt; omega)
  · exact tableAddr.symm ▸ c.constantsValid
  · rw [tableAddr, resultAddr]
    exact fun p both => c.outputConstants p both.symm
  · rw [squaredAddr]
    exact extract _ c.squaredValid c.stackSquared c.readSquare 12 (by change _ ≤ 96; decide)
  · rw [squaredAddr, same _ c.squaredValid c.stackSquared 12 _ (by change _ ≤ 96; decide) rfl]
    exact c.squareValue
  · exact squaredAddr.symm ▸ c.squaredValid
  · rw [squaredAddr, resultAddr]
    exact fun p both => c.outputSquared p both.symm

end Crypto.BlsFp2MulStandard.ARM64
