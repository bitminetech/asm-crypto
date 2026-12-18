import Proofs.BlsAggregate.ARMSpace
import Proofs.BlsG2Uncompress.ARMLocalMemory

set_option maxRecDepth 25000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Add (source inputValue inputSlot)
open Crypto.BlsG2Add.ARM64 (imageRegion constantPool squaredPool squarePool oneRegion
  ImagesLoaded layout stackRegion)
open Crypto.BlsG2Uncompress.ARM64 (word_of_same_cells words_of_same_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.Kzg.FrMul (pack)
open EthLib.Cryptography.Bls (G2)

def addShared (base x : Address) :=
  (∃ j, (imageRegion base j).Contains x) ∨ (constantPool base).Contains x ∨
    (squaredPool base).Contains x ∨ (oneRegion base).Contains x ∨ (∃ j, (squarePool base j).Contains x)

structure AdditionImage (base : Address) (o : State) : Prop where
  apart : ∀ p, (layoutAt o).area.Contains p → ¬addShared base p
  alignedLink : (o.pc + 220#64).toNat % 4 = 0
  code : ImagesLoaded base o
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : (constantPool base).Valid
  squaredValid : (squaredPool base).Valid
  readPool : ∀ p, (constantPool base).Contains p → o.mem.canRead p 1 = true
  readSquared : ∀ p, (squaredPool base).Contains p → o.mem.canRead p 1 = true
  modulusMatches : readWords o.mem (constantPool base).base = modulusWords
  inverseMatches : o.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords o.mem (squaredPool base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  alignedBase : base.toNat % 8 = 0
  squarePoolValid : ∀ operation, (squarePool base operation).Valid
  readSquarePool : ∀ operation p, (squarePool base operation).Contains p → o.mem.canRead p 1 = true
  squareModuli : ∀ operation, readWords o.mem (squarePool base operation).base = modulusWords
  squareInverse : o.mem.read64 ((squarePool base .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  readOne : ∀ p, (oneRegion base).Contains p → o.mem.canRead p 1 = true
  oneMatches : (readWords o.mem (oneRegion base).base).value = 2^384 % modulus

theorem Access.add {o s : State} {i : Nat} {p q : G2} (a : Access o)
    (img : AdditionImage (addBase o.pc) o) (run : Reached o s) (r : Summing o i p q s) :
    ∃ c : BlsG2Add.ARM64.Resources (addBase o.pc), c.cpu = s := by
  let base := addBase o.pc
  let f := layoutAt o
  let first := side i
  have g := a.placed.good
  have dest : (BlsG2Add.ARM64.layout s).destination = f.address (!first) := r.dest
  have output : pointRegion (BlsG2Add.ARM64.layout s).destination = f.buffer (!first) := by
    rw [Stack.buffer_eq,dest];rfl
  have src (b : Bool) : source (BlsG2Add.ARM64.layout s) b = if b then f.low + 288#64 else f.address first := by
    cases b
    · exact r.first
    · exact r.second
  have inputs (b : Bool) : pointRegion (source (BlsG2Add.ARM64.layout s) b) = if b then f.point else f.buffer first := by
    rw [src,Stack.point_eq,Stack.buffer_eq]
    cases b <;> rfl
  have sourceIn (b : Bool) (x) (hit : (pointRegion (source (BlsG2Add.ARM64.layout s) b)).Contains x) :
      f.workspace.Contains x := by
    rw [inputs] at hit
    cases b
    · exact g.buffer_inside first x hit
    · exact g.point_inside x hit
  have resultIn (x) (hit : (pointRegion (BlsG2Add.ARM64.layout s).destination).Contains x) : f.workspace.Contains x :=
    g.buffer_inside (!first) x (by rw [← output];exact hit)
  have child (x) (hit : (stackRegion s).Contains x) : f.callee.Contains x := by
    rw [stackRegion,r.regs.stack] at hit
    exact g.localStack 2048 (by change 2048 ≤ 2592;decide) _ hit
  have stable (x) (h : addShared base x) : s.mem.cells x = o.mem.cells x :=
    a.unchanged r.data.acc.stable x (fun k => img.apart _ k h)
  have pool x (h : (constantPool base).Contains x) := stable x (.inr (.inl h))
  have square j x (h : (squarePool base j).Contains x) :=
    stable x (.inr (.inr (.inr (.inr ⟨j,h⟩))))
  have stk x (hit : (stackRegion s).Contains x) := img.apart x (g.child_inside _ (child _ hit))
  have out x (hit : (pointRegion (BlsG2Add.ARM64.layout s).destination).Contains x) := img.apart x (a.inside _ (resultIn _ hit))
  obtain ⟨_,path⟩ := id run
  refine ⟨{
    cpu := s, pc := r.entry, live := r.live
    code := fun j => path.keeps_code (img.code j)
    codeValid := img.codeValid, poolValid := img.poolValid, squaredValid := img.squaredValid
    stackValid := ?_, sourceValid := ?_, outputValid := by rw [output]; exact g.buffer_valid _
    disjoint := ?_
    stackSource := fun b x h => g.callee_workspace x ⟨child _ h.1,sourceIn b _ h.2⟩
    stackOutput := fun x h => g.callee_workspace x ⟨child _ h.1,resultIn _ h.2⟩
    stackPool := fun x h => stk x h.1 (.inr (.inl h.2))
    stackSquared := fun x h => stk x h.1 (.inr (.inr (.inl h.2)))
    stackCode := fun j x h => stk x h.1 (.inl ⟨j,h.2⟩)
    outPool := fun x h => out x h.1 (.inr (.inl h.2))
    outSquared := fun x h => out x h.1 (.inr (.inr (.inl h.2)))
    outCode := fun j x h => out x h.1 (.inl ⟨j,h.2⟩)
    readSource := fun b x h => run.read (a.stackRead x (a.inside _ (sourceIn b _ h)))
    readPool := fun x h => run.read (img.readPool x h)
    readSquared := fun x h => run.read (img.readSquared x h)
    readStack := fun x h => run.read (a.stackRead x (g.child_inside x (child _ h)))
    writeStack := fun x h => run.write (a.stackWrite x (g.child_inside x (child _ h)))
    writeOutput := fun x h => run.write (a.stackWrite x (a.inside _ (resultIn _ h)))
    aligned := a.stack r.regs.stack, alignedReturn := by rw [r.link];exact img.alignedLink
    alignedSource := ?_, alignedOutput := by rw [dest];exact a.buffer _
    canonical := ?_
    modulusMatches := ?_, inverseMatches := ?_, squaredMatches := ?_, alignedBase := img.alignedBase
    squarePoolValid := img.squarePoolValid
    stackSquarePool := fun j x h => stk x h.1 (.inr (.inr (.inr (.inr ⟨j,h.2⟩))))
    outSquarePool := fun j x h => out x h.1 (.inr (.inr (.inr (.inr ⟨j,h.2⟩))))
    readSquarePool := fun j x h => run.read (img.readSquarePool j x h)
    squareModuli := ?_, squareInverse := ?_, oneValid := img.oneValid
    stackOne := fun x h => stk x h.1 (.inr (.inr (.inr (.inl h.2))))
    outOne := fun x h => out x h.1 (.inr (.inr (.inr (.inl h.2))))
    readOne := fun x h => run.read (img.readOne x h)
    oneMatches := ?_
  },rfl⟩
  · change (Crypto.HMACSHA256.stackRegion s.sp 2048).Valid
    rw [r.regs.stack]
    exact Crypto.HMACSHA256.stackRegion_valid _ _ (Nat.le_trans (by change 2048 ≤ 2592;decide) g.child_room)
  · intro b
    rw [inputs]
    cases b
    · exact g.buffer_valid _
    · exact a.pointValid
  · intro b
    rw [inputs,output]
    cases b
    · exact fun x h => g.opposite first x ⟨h.2,h.1⟩
    · exact fun x h => g.point_buffer (!first) x ⟨h.2,h.1⟩
  · intro b
    rw [src]
    cases b
    · exact a.buffer _
    · have h := a.point
      rw [Stack.point_eq] at h
      exact h
  · intro b j
    unfold inputValue inputSlot
    rw [src]
    cases b
    · exact r.data.acc.value.canonical j
    · exact r.data.next.canonical j
  · exact (words_of_same_cells _ img.poolValid (by exact of_decide_eq_true rfl) pool).trans img.modulusMatches
  · exact (word_of_same_cells _ img.poolValid 48 (by exact of_decide_eq_true rfl) pool).trans img.inverseMatches
  · have words : BlsFp2Mul.ARM64.readWords s.mem (squaredPool base).base 12 =
        BlsFp2Mul.ARM64.readWords o.mem (squaredPool base).base 12 := by
      unfold BlsFp2Mul.ARM64.readWords
      apply List.map_congr_left
      intro j hj
      have bound := List.mem_range.mp hj
      exact word_of_same_cells _ img.squaredValid (8*j) (by change 8*j+8 ≤ 96;omega)
        (fun x h => stable x (.inr (.inr (.inl h))))
    exact (congrArg pack words).trans img.squaredMatches
  · intro j
    exact (words_of_same_cells _ (img.squarePoolValid j) (by cases j <;> exact of_decide_eq_true rfl)
      (square j)).trans (img.squareModuli j)
  · exact (word_of_same_cells _ (img.squarePoolValid .multiply) 48 (by exact of_decide_eq_true rfl)
      (square .multiply)).trans img.squareInverse
  · rw [words_of_same_cells _ img.oneValid (by change 48 ≤ 48;decide)
      (fun x h => stable x (.inr (.inr (.inr (.inl h)))))]
    exact img.oneMatches

#print axioms Access.add

end Crypto.BlsAggregate.ARM64
