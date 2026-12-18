import Proofs.BlsG2Mul.ARMInitMemory
import Proofs.BlsG2Mul.ARMCaptureReplay
import Proofs.BlsG2Add.ARMWindows
import Proofs.BlsG2Mul.ARMCounterInit
import Proofs.BlsG2Mul.ARMReturn
import Proofs.BlsG2Mul.ARMControlTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (local_codeLoaded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG2Add.ARM64 (constantPool squaredPool squarePool constantsAt Context)

def point (s : State) := s.readReg64 .x0
def scalar (s : State) := s.readReg64 .x1
def output (s : State) := s.readReg64 .x2
def scalarRegion (s : State) : Region := ⟨scalar s,32⟩
def stackRegion (s : State) : Region := ⟨s.sp-2720#64,2720⟩
def work (s : State) := s.sp-672#64
def childStack (s : State) := slice (stackRegion s) 0 2048
def saved (s : State) := slice (stackRegion s) 2624 96

def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base,576⟩
  | .child r => BlsG2Add.ARM64.imageRegion (addBase base) r

def scopeAt (base : Word) (s : State) : BorrowScope where
  shared p := (∃ i, (imageRegion base i).Contains p) ∨ constantsAt (addBase base) p ∨
    (oneRegion base).Contains p ∨ (pointRegion (point s)).Contains p ∨ (scalarRegion s).Contains p
  exclusive p := (pointRegion (output s)).Contains p ∨ (stackRegion s).Contains p

def ImagesLoaded (base : Word) (s : State) : Prop :=
  ∀ image : Image, (image.program base).CodeLoaded s.mem

structure Resources (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : ImagesLoaded base cpu
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : (constantPool (addBase base)).Valid
  squaredValid : (squaredPool (addBase base)).Valid
  stackValid : (stackRegion cpu).Valid
  sourceValid : (pointRegion (point cpu)).Valid
  outputValid : (pointRegion (output cpu)).Valid
  disjoint : (pointRegion (output cpu)).Disjoint (pointRegion (point cpu))
  stackSource : (stackRegion cpu).Disjoint (pointRegion (point cpu))
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (output cpu))
  stackPool : (stackRegion cpu).Disjoint (constantPool (addBase base))
  stackSquared : (stackRegion cpu).Disjoint (squaredPool (addBase base))
  stackCode : ∀ image, (stackRegion cpu).Disjoint (imageRegion base image)
  outPool : (pointRegion (output cpu)).Disjoint (constantPool (addBase base))
  outSquared : (pointRegion (output cpu)).Disjoint (squaredPool (addBase base))
  outCode : ∀ image, (pointRegion (output cpu)).Disjoint (imageRegion base image)
  readSource : ∀ p, (pointRegion (point cpu)).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (constantPool (addBase base)).Contains p → cpu.mem.canRead p 1 = true
  readSquared : ∀ p, (squaredPool (addBase base)).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  scalarValid : (scalarRegion cpu).Valid
  stackScalar : (stackRegion cpu).Disjoint (scalarRegion cpu)
  outScalar : (pointRegion (output cpu)).Disjoint (scalarRegion cpu)
  alignedScalar : (scalar cpu).toNat % 8 = 0
  readScalar : ∀ p, (scalarRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (pointRegion (output cpu)).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (pointRegion (output cpu)).Contains p → cpu.mem.canWrite p 1 = true
  aligned : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedSource : (point cpu).toNat % 8 = 0
  alignedOutput : (output cpu).toNat % 8 = 0
  canonical : Canonical cpu.mem (point cpu)
  modulusMatches : readWords cpu.mem (constantPool (addBase base)).base = modulusWords
  inverseMatches : cpu.mem.read64 ((constantPool (addBase base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords cpu.mem (squaredPool (addBase base)).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  alignedBase : base.toNat % 8 = 0
  squarePoolValid : ∀ operation, (squarePool (addBase base) operation).Valid
  stackSquarePool : ∀ operation, (stackRegion cpu).Disjoint (squarePool (addBase base) operation)
  outSquarePool : ∀ operation, (pointRegion (output cpu)).Disjoint (squarePool (addBase base) operation)
  readSquarePool : ∀ operation p, (squarePool (addBase base) operation).Contains p → cpu.mem.canRead p 1 = true
  squareModuli : ∀ operation, readWords cpu.mem (squarePool (addBase base) operation).base = modulusWords
  squareInverse : cpu.mem.read64 ((squarePool (addBase base) .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  stackOne : (stackRegion cpu).Disjoint (oneRegion base)
  outOne : (pointRegion (output cpu)).Disjoint (oneRegion base)
  readOne : ∀ p, (oneRegion base).Contains p → cpu.mem.canRead p 1 = true
  oneMatches : (readWords cpu.mem (oneRegion base).base).value = 2^384 % modulus

structure Invocation (base : Word) extends Resources base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem LinkedExecution.keeps_read {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep op => exact BlsFp6Mul.ARM64.local_readable _ op _ p n read
    | call => exact read
    | pure valid => simpa only [valid.keepsMemory] using read

theorem advance_context {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (c : Invocation base) (ctx : Context (addBase base) c.cpu s) (path : LinkedExecution base s events t)
    (same : ∀ p, constantsAt (addBase base) p → t.mem.cells p = s.mem.cells p) :
    Context (addBase base) c.cpu t := by
  have field : (fieldRegion (constantPool (addBase base)).base).Valid := by
    have fit := c.poolValid
    change (constantPool (addBase base)).base.toNat + 56 ≤ 2^64 at fit
    change (constantPool (addBase base)).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨fun p => (path.keeps_permissions p).trans (ctx.perms p),
    fun p n h => LinkedExecution.keeps_read path p n (ctx.readable p n h), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ctx.modulus]
    apply read_field_agree _ field
    intro p inside
    apply same p ∘ Or.inl
    change _ ∧ p.toNat < (constantPool (addBase base)).base.toNat + 48 at inside
    exact ⟨inside.1, by change p.toNat < (constantPool (addBase base)).base.toNat + 56; omega⟩
  · rw [← ctx.inverse]
    apply read64_eq_of_cells
    intro i
    apply same _ ∘ Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change 48 + i.val < 56; have := i.isLt; omega)
  · rw [← ctx.squared]
    apply congrArg pack
    exact BlsFp2Mul.ARM64.readWords_of_cells _ _ c.squaredValid (fun p held => same p (.inr (.inl held)))

  · intro op
    rw [← ctx.squareModulus op]
    have sameRegion : fieldRegion (squarePool (addBase base) op).base = BlsFp12Conjugate.slice (squarePool (addBase base) op) 0 48 := by
      simp [fieldRegion, BlsFp12Conjugate.slice]
    apply read_field_agree _
    · rw [sameRegion]
      exact BlsFp12Conjugate.slice_valid _ _ _ (c.squarePoolValid op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (by decide)
    · intro p held
      apply same p (.inr (.inr ⟨op, ?_⟩))
      rw [sameRegion] at held
      exact BlsFp12Conjugate.slice_inside _ _ _ (c.squarePoolValid op)
        (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (by decide) p held
  · rw [← ctx.squareInv]
    apply read64_eq_of_cells
    intro i
    apply same _ (.inr (.inr ⟨.multiply, ?_⟩))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.squarePoolValid _) _ (by change 48 + i.val < 56; have := i.isLt; omega)

variable {base : Word} {s t : State} {events : List InstructionObservation}

structure Current (c : Invocation base) (s : State) : Prop where
  images : ImagesLoaded base s
  context : Context (addBase base) c.cpu s
  one : (readWords s.mem (oneRegion base).base).value = 2^384 % modulus
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem current (c : Invocation base) : Current c c.cpu :=
  ⟨c.code,⟨fun _ => rfl, fun _ _ h => h, c.modulusMatches, c.inverseMatches, c.squaredMatches,
    c.squareModuli,c.squareInverse⟩,c.oneMatches,fun _ _ => rfl⟩

theorem Invocation.separate (c : Invocation base) (p : Word) (const : constantsAt (addBase base) p) :
    ¬(scopeAt base c.cpu).exclusive p := by
  rintro (out | st)
  · rcases const with h | h | ⟨op,h⟩
    · exact c.outPool p ⟨out,h⟩
    · exact c.outSquared p ⟨out,h⟩
    · exact c.outSquarePool op p ⟨out,h⟩
  · rcases const with h | h | ⟨op,h⟩
    · exact c.stackPool p ⟨st,h⟩
    · exact c.stackSquared p ⟨st,h⟩
    · exact c.stackSquarePool op p ⟨st,h⟩

theorem Current.advance {c : Invocation base} (h : Current c s)
    (run : LinkedExecution base s events t)
    (frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → t.mem.cells p = s.mem.cells p) : Current c t := by
  refine ⟨fun i => run.keeps_code (h.images i),
    advance_context c h.context run (fun p hp => frame p (c.separate p hp)),?_,
    fun p hp => (frame p hp).trans (h.outside p hp)⟩
  rw [← h.one]
  apply congrArg Crypto.BlsFpNeg.Words.value
  apply read_field_agree _ (show (fieldRegion (oneRegion base).base).Valid from c.oneValid)
  intro p hit
  exact frame p (fun h => h.elim (fun out => c.outOne _ ⟨out,hit⟩) (fun st => c.stackOne _ ⟨st,hit⟩))

#print axioms Current.advance
end Crypto.BlsG2Mul.ARM64
