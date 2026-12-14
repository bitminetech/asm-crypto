import Proofs.BlsFp12MulStandard.ARMLinked
import Proofs.BlsFp12MulStandard.Flow

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Inverse.ARM64 (childBase)

def stackBytes : Nat := 2992

def frame (s : State) : Region := stackRegion s.sp stackBytes

def layout (s : State) : Layout :=
  ⟨fun g => match g with
    | .input => s.readReg64 .x0
    | .scratch => s.sp - 1248#64
    | .other => s.readReg64 .x1
    | .sums => s.sp - 1248#64 + 576#64
    | .result => s.readReg64 .x2,
    regionSlice (frame s) 0 1744⟩

def saved (s : State) : Region := regionSlice (frame s) 2896 96

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def multiplyBase (base : Address) : Address := childBase base arm64MulDelta

def constants (base : Address) : Region := BlsFp6MulStandard.ARM64.constantPool (multiplyBase base)
def squared (base : Address) : Region := BlsFp6MulStandard.ARM64.mulConstants (multiplyBase base)

inductive ModulusUse where
  | multiply (op : BlsFp6MulStandard.ARM64.ScalarOp)
  | product | add | subtract | rotate (hi : Bool)

def pool (base : Address) : ModulusUse → Region
  | .multiply op => BlsFp6MulStandard.ARM64.scalarPool (multiplyBase base) op
  | .product => constants base
  | .subtract => BlsFp6SubStandard.ARM64.pool (subBase base)
  | .add => BlsFp6AddStandard.ARM64.pool (addBase base)
  | .rotate hi => BlsFp2MulNrStandard.ARM64.pool (rotateChild base) hi

def constantMember (base p : Address) : Prop :=
    BlsFp6MulStandard.ARM64.constantMember (multiplyBase base) p ∨
    ∃ op, (pool base op).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantMember base p ∨ (((layout s).region .input).Contains p ∨ ((layout s).region .other).Contains p)
  exclusive p := ((layout s).region .result).Contains p ∨ (frame s).Contains p

structure ConstantValues (base : Address) (m : Arm64.Memory) : Prop where
  moduli : ∀ op, readWords m (pool base op).base = modulusWords
  modulusValue : Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords m (constants base).base 6) = modulus
  inverseValue : m.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords m (squared base).base 12) = modulus * modulus

structure Invocation (base : Address) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedBase : base.toNat % 8 = 0
  validPool : ∀ op, (pool base op).Valid
  alignedPool : ∀ op, (pool base op).base.toNat % 8 = 0
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : ((layout cpu).base .input).toNat % 8 = 0
  alignedOther : ((layout cpu).base .other).toNat % 8 = 0
  alignedOutput : ((layout cpu).base .result).toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  validInput : ((layout cpu).region .input).Valid
  validOther : ((layout cpu).region .other).Valid
  validOutput : ((layout cpu).region .result).Valid
  inputOutput : ((layout cpu).region .input).Disjoint ((layout cpu).region .result)
  otherOutput : ((layout cpu).region .other).Disjoint ((layout cpu).region .result)
  inputStack : ((layout cpu).region .input).Disjoint (frame cpu)
  otherStack : ((layout cpu).region .other).Disjoint (frame cpu)
  outputStack : ((layout cpu).region .result).Disjoint (frame cpu)
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  validConstants : (constants base).Valid
  alignedConstants : (constants base).base.toNat % 8 = 0
  validSquare : (squared base).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantMember base p
  readInput : ∀ p, ((layout cpu).region .input).Contains p → cpu.mem.canRead p 1 = true
  readOther : ∀ p, ((layout cpu).region .other).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, ((layout cpu).region .result).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, ((layout cpu).region .result).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  canonical : ∀ i, (coefficients (layout cpu) cpu.mem .input i).canonical
  canonicalOther : ∀ i, (coefficients (layout cpu) cpu.mem .other i).canonical
  constantValues : ConstantValues base cpu.mem

structure ClosedInvocation (base : Address) extends Invocation base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : State) :
    (layout s).region .scratch = regionSlice (frame s) 1744 576 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem sums_slice (s : State) :
    (layout s).region .sums = regionSlice (frame s) 2320 576 := by
  have address : s.sp - 1248#64 + 576#64 = s.sp - 2992#64 + 2320#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 576) address

theorem child_inside {base : Address} (c : Invocation base) (p : Address)
    (member : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1744 ≤ 2992; decide) p member

theorem work_inside {base : Address} (c : Invocation base) (p : Address)
    (member : ((layout c.cpu).region .scratch).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at member
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1744 + 576 ≤ 2992; decide) p member

theorem sums_inside {base : Address} (c : Invocation base) (p : Address)
    (member : ((layout c.cpu).region .sums).Contains p) : (frame c.cpu).Contains p := by
  rw [sums_slice] at member
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 2320 + 576 ≤ 2992; decide) p member

theorem valid_layout {base : Address} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.validInput
    · exact c.validOther
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1744 + 576 ≤ 2992; decide)
    · rw [sums_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 2320 + 576 ≤ 2992; decide)
    · exact c.validOutput
  · intro g h distinct writable p both
    have apart : ((layout c.cpu).region .scratch).Disjoint ((layout c.cpu).region .sums) := by
      rw [work_slice, sums_slice]
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 2320 + 576 ≤ 2992; decide)
    cases g <;> cases h
    · exact distinct rfl
    · exact absurd writable (by decide)
    · exact c.inputStack p ⟨both.1, work_inside c p both.2⟩
    · exact c.inputStack p ⟨both.1, sums_inside c p both.2⟩
    · exact c.inputOutput p both
    · exact absurd writable (by decide)
    · exact distinct rfl
    · exact c.otherStack p ⟨both.1, work_inside c p both.2⟩
    · exact c.otherStack p ⟨both.1, sums_inside c p both.2⟩
    · exact c.otherOutput p both
    · exact c.inputStack p ⟨both.2, work_inside c p both.1⟩
    · exact c.otherStack p ⟨both.2, work_inside c p both.1⟩
    · exact distinct rfl
    · exact apart p both
    · exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
    · exact c.inputStack p ⟨both.2, sums_inside c p both.1⟩
    · exact c.otherStack p ⟨both.2, sums_inside c p both.1⟩
    · exact apart p both.symm
    · exact distinct rfl
    · exact c.outputStack p ⟨both.2, sums_inside c p both.1⟩
    · exact c.inputOutput p both.symm
    · exact c.otherOutput p both.symm
    · exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
    · exact c.outputStack p ⟨both.1, sums_inside c p both.2⟩
    · exact distinct rfl
  · intro g p both
    cases g
    · exact c.inputStack p ⟨both.2, child_inside c p both.1⟩
    · exact c.otherStack p ⟨both.2, child_inside c p both.1⟩
    · rw [work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1744 + 576 ≤ 2992; decide) p both
    · rw [sums_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 2320 + 576 ≤ 2992; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

end Crypto.BlsFp12MulStandard.ARM64
