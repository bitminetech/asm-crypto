import Proofs.BlsFp12MulLineStandard.ARMLinked
import Proofs.BlsFp12MulLineStandard.Layout
import Proofs.BlsFp2Mul.ARMInvocation

namespace Crypto.BlsFp12MulLineStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def stackBytes : Nat := 1744

def frame (s : State) : Region := stackRegion s.sp stackBytes

def layout (s : State) : Layout :=
  ⟨(fun b => match b.val with | 0 => s.readReg64 .x0 | 1 => s.readReg64 .x0 + 288#64 | _ => s.readReg64 .x1), s.sp - 576#64, s.readReg64 .x2, regionSlice (frame s) 0 1168⟩

def saved (s : State) : Region := regionSlice (frame s) 1648 96

def inputArea (s : State) (b : Fin 3) : Region := (layout s).group (.input b)
def outputArea (s : State) : Region := (layout s).group .result

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def mulConstants (base : Address) : Region :=
  Crypto.BlsFp2MulStandard.ARM64.squared (childBase base arm64MulDelta)

def constantPool (base : Address) : Region :=
  Crypto.BlsFp2MulStandard.ARM64.constants (childBase base arm64MulDelta)

inductive ScalarOp where
  | add | subtract

def scalarPool (base : Address) : ScalarOp → Region
  | .add => Crypto.BlsFp2AddStandard.ARM64.pool (childBase base arm64AddDelta)
  | .subtract => Crypto.BlsFp2SubStandard.ARM64.pool (childBase base arm64SubDelta)

def constantMember (base p : Address) : Prop :=
  (mulConstants base).Contains p ∨ (constantPool base).Contains p ∨ ∃ op, (scalarPool base op).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantMember base p ∨ ∃ b, (inputArea s b).Contains p
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Address) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : ∀ b, ((layout cpu).inputBase b).toNat % 8 = 0
  alignedOutput : (layout cpu).resultBase.toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  validInput : ∀ b, (inputArea cpu b).Valid
  validOutput : (outputArea cpu).Valid
  inputOutput : ∀ b, (inputArea cpu b).Disjoint (outputArea cpu)
  inputStack : ∀ b, (inputArea cpu b).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  alignedBase : base.toNat % 8 = 0
  poolValid : (constantPool base).Valid
  scalarPoolValid : ∀ op, (scalarPool base op).Valid
  scalarPoolAligned : ∀ op, (scalarPool base op).base.toNat % 8 = 0
  scalarModuli : ∀ op, readWords cpu.mem (scalarPool base op).base = modulusWords
  poolModulus : readWords cpu.mem (constantPool base).base = modulusWords
  poolInverse : cpu.mem.read64 ((constantPool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  validSquare : (mulConstants base).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬ constantMember base p
  readInput : ∀ b p, (inputArea cpu b).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  canonical : ∀ b, Crypto.BlsFp6Mul.canonical (Crypto.BlsFp6Neg.readFp6 cpu.mem ((layout cpu).inputBase b)).bytes
  squareValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (mulConstants base).base 12) = modulus * modulus

structure ClosedInvocation (base : Address) extends Invocation base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : State) : (layout s).group .work = regionSlice (frame s) 1168 480 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem child_inside {base : Address} (c : Invocation base) (p : Address)
    (member : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1168 ≤ 1744; decide) p member

theorem work_inside {base : Address} (c : Invocation base) (p : Address)
    (member : ((layout c.cpu).group .work).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at member
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1168 + 480 ≤ 1744; decide) p member

theorem valid_layout {base : Address} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.validInput _
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1168 + 480 ≤ 1744; decide)
    · exact c.validOutput
  · intro g h write ne p both
    cases g <;> cases h
    all_goals first
      | exact write _ rfl
      | exact ne rfl
      | exact c.inputOutput _ p both
      | exact c.inputOutput _ p both.symm
      | exact c.inputStack _ p ⟨both.1, work_inside c p both.2⟩
      | exact c.inputStack _ p ⟨both.2, work_inside c p both.1⟩
      | exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
  · intro g p both
    cases g
    · exact c.inputStack _ p ⟨both.2, child_inside c p both.1⟩
    · rw [work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1168 + 480 ≤ 1744; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

end Crypto.BlsFp12MulLineStandard.ARM64
