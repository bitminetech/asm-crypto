import Proofs.BlsMiller.ARMTables
import Proofs.BlsMillerAdd.Constant
import Proofs.BlsG2Double.ARMWindows

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1450000
namespace Crypto.BlsMiller.ARM64

open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff caller_region_contains_offset)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Arm64 (State Memory)

def extent (k : Bool) (base : Word) : Image k → Region
  | .main => ⟨base, if k then 412 else 680⟩
  | .addition _ .wrapper => BlsFp2AddStandard.ARM64.wrapperRegion (anchor k base .add)
  | .addition _ .scalar => BlsFp2AddStandard.ARM64.scalarRegion (anchor k base .add)
  | .subtract .wrapper => BlsFp2SubStandard.ARM64.wrapperRegion (anchor k base .sub)
  | .subtract .scalar => BlsFp2SubStandard.ARM64.scalarRegion (anchor k base .sub)
  | .multiply => BlsFp2MulStandard.ARM64.codeRegion (anchor k base .mul)
  | .neg => BlsFp2NegStandard.ARM64.imageRegion (anchor k base .neg)
  | .square i => BlsFp2SquareStandard.ARM64.imageRegion (anchor k base .square) i
  | .scale .wrapper => BlsFp2MulFpStandard.ARM64.wrapperRegion (anchor k base .scaleX)
  | .scale .scalar => BlsFp2MulFpStandard.ARM64.scalarRegion (anchor k base .scaleX)
  | .sum _ i => BlsG2Add.ARM64.imageRegion (sumAnchor base) i

def scopeAt (k : Bool) (base : Word) (l : Layout) (own : Nat) : BorrowScope where
  shared p := (∃ i, (extent k base i).Contains p) ∨ (constantPool k base).Contains p ∨
    (squaredPool k base).Contains p ∨ (∃ op, (squarePool k base op).Contains p) ∨
    (negPool k base).Contains p ∨ (k = true ∧ (oneRegion base).Contains p) ∨ externalInput l p
  exclusive := owned l own

structure Bounds (k : Bool) (base : Word) (l : Layout) (own : Nat) : Prop where
  space : Space l own
  aligned : Aligned l
  kind : l.addition = k
  room : 384 ≤ l.spill.bytes
  codeValid : ∀ i, (extent k base i).Valid
  codeFixed : ∀ i, Fixed l own (extent k base i)
  poolValid : (constantPool k base).Valid
  poolFixed : Fixed l own (constantPool k base)
  squareValid : ∀ op, (squarePool k base op).Valid
  squareFixed : ∀ op, Fixed l own (squarePool k base op)
  squaredValid : (squaredPool k base).Valid
  squaredFixed : Fixed l own (squaredPool k base)
  negValid : (negPool k base).Valid
  negFixed : Fixed l own (negPool k base)
  alignedBase : base.toNat % 8 = 0

abbrev Readable (m : Memory) (r : Region) := Allows (fun p => m.canRead p 1 = true) r

structure Context (k : Bool) (base : Word) (l : Layout) (own : Nat) (s : State) : Prop where
  bounds : Bounds k base l own
  code : ∀ i, (program k base i).CodeLoaded s.mem
  memory : MemoryGrants l own s.mem
  readPool : Readable s.mem (constantPool k base)
  readSquared : Readable s.mem (squaredPool k base)
  readSquare : ∀ op, Readable s.mem (squarePool k base op)
  readNeg : Readable s.mem (negPool k base)
  readOne : k = true → Readable s.mem (oneRegion base)
  modulus : readWords s.mem (constantPool k base).base = modulusWords
  inverse : s.mem.read64 ((constantPool k base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squared : pack (BlsFp2Mul.ARM64.readWords s.mem (squaredPool k base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  squareModulus : ∀ op, readWords s.mem (squarePool k base op).base = modulusWords
  squareInverse : s.mem.read64 ((squarePool k base .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  neg : readWords s.mem (negPool k base).base = modulusWords
  one : k = true → BlsMillerAdd.Constant l own s.mem (oneRegion base).base

variable {k : Bool} {base : Word} {l : Layout} {own : Nat} {s t : State}
  {es : List InstructionObservation}

theorem read_after (path : Path k base s es t) (p : Word) (n : Nat) (h : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact h
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep op => exact BlsFp6Mul.ARM64.local_readable _ op _ p n h
    | call => exact h
    | pure effect => rwa [effect.keepsMemory]

theorem write_after (path : Path k base s es t) (p : Word) (n : Nat) (h : s.mem.canWrite p n = true) :
    t.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  rw [path.keeps_permissions]
  exact (allPerm_true_iff _ _ _ _).mp h i hi

theorem Context.advance (a : Context k base l own s) (path : Path k base s es t)
    (same : ∀ p, ¬owned l own p → t.mem.cells p = s.mem.cells p) : Context k base l own t := by
  have b := a.bounds
  have grant {r : Region} (g : Readable s.mem r) : Readable t.mem r :=
    fun p hit => read_after path p 1 (g p hit)
  have field (r : Region) (valid : r.Valid) (fit : 48 ≤ r.bytes) (fixed : Fixed l own r) :
      readWords t.mem r.base = readWords s.mem r.base := by
    apply BlsFp2Mul.read_field_agree
    · change r.base.toNat + 48 ≤ 2^64
      change r.base.toNat + r.bytes ≤ 2^64 at valid
      omega
    intro p h
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 48 at h
    exact same p (fun hit => fixed p hit ⟨h.1,by omega⟩)
  have inv (r : Region) (valid : r.Valid) (fit : 56 ≤ r.bytes) (fixed : Fixed l own r) :
      t.mem.read64 (r.base + 48#64) = s.mem.read64 (r.base + 48#64) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply same
    intro hit
    apply fixed _ hit
    rw [BitVec.add_assoc,show 48#64 = BitVec.ofNat 64 48 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  refine ⟨b,fun i => path.keeps_code (a.code i),⟨b.space,
    fun p hit => read_after path _ _ (a.memory.reads p hit),
    fun p hit => write_after path _ _ (a.memory.writes p hit)⟩,grant a.readPool,grant a.readSquared,
    fun op => grant (a.readSquare op),grant a.readNeg,fun h => grant (a.readOne h),
    ?_,?_,?_,?_,?_,?_,fun add => (a.one add).preserve same⟩
  · exact (field _ b.poolValid (by change 48 ≤ 56; decide) b.poolFixed).trans a.modulus
  · exact (inv _ b.poolValid (Nat.le_refl 56) b.poolFixed).trans a.inverse
  · rw [← a.squared]
    exact congrArg pack (BlsFp2Mul.ARM64.readWords_of_cells _ _ b.squaredValid
      (fun p h => same p (fun hit => b.squaredFixed p hit h)))
  · intro op
    exact (field _ (b.squareValid op) (by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56))
      (b.squareFixed op)).trans (a.squareModulus op)
  · exact (inv _ (b.squareValid .multiply) (Nat.le_refl 56) (b.squareFixed .multiply)).trans a.squareInverse
  · exact (field _ b.negValid (Nat.le_refl 48) b.negFixed).trans a.neg

#print axioms read_after
#print axioms write_after
#print axioms Context.advance

end Crypto.BlsMiller.ARM64
