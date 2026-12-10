import Proofs.BlsG1Add.ARMStandardSelectorInit
import Proofs.BlsG1Add.ARMStandardSelectCall

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion slices_disjoint)

theorem predicate_rights {base : Word} (c : Invocation base) {s : State}
    (ready : AtSelector base c.cpu s 8) : PredicateRights s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ready.args.work]
    exact read_operand c ready.ctx (.temporary 4)
  · rw [ready.args.work]
    exact read_operand c ready.ctx (.temporary 5)
  · rw [ready.args.work]
    exact read_operand c ready.ctx (.temporary 2)
  · rw [ready.args.work]
    exact read_operand c ready.ctx (.temporary 3)
  · rw [ready.args.first]
    exact read_operand c ready.ctx (.first 2)
  · rw [ready.args.second]
    exact read_operand c ready.ctx (.second 2)

theorem point_slice (s : State) (off : Nat) :
    pointRegion ((layout s).work + BitVec.ofNat 64 off) = slice (stackRegion s) (608+off) 144 := by
  unfold pointRegion layout stackRegion slice
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  bv_omega

theorem point_valid {base : Word} (c : Invocation base) (off : Nat) (fit : off+144 ≤ 720) :
    (pointRegion ((layout c.cpu).work + BitVec.ofNat 64 off)).Valid := by
  rw [point_slice]
  exact slice_valid _ _ _ c.stackValid (by change 608+off+144 ≤ 1424; omega) (by decide)

theorem point_inside {base : Word} (c : Invocation base) (off : Nat) (fit : off+144 ≤ 720)
    (p : Word) (here : (pointRegion ((layout c.cpu).work + BitVec.ofNat 64 off)).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [point_slice] at here
  exact slice_inside _ _ _ c.stackValid (by change 608+off+144 ≤ 1424; omega) (by decide) p here

theorem fill_placement {base : Word} (c : Invocation base) {s : State}
    (ready : AtSelector base c.cpu s 8) (p : PredicateFacts s (predicates s)) :
    poolPtr (poolEntry s) = (onePool base).base ∧
      infinityDst (poolEntry s) = (layout c.cpu).work ∧ (poolEntry s).mem = s.mem := by
  have pool := pool_position s
  refine ⟨?_, pool.2.trans ((p.keep.regs 3 (by decide)).trans ready.args.work),
    (locate_pool (predicates s)).2.2.1.trans p.effect.mem⟩
  rw [pool.1, p.effect.pc, ready.pc]
  unfold selectorBase onePool
  simp only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  rfl

theorem fill_rights {base : Word} (c : Invocation base) {s : State}
    (ready : AtSelector base c.cpu s 8) (facts : PredicateFacts s (predicates s)) :
    FillRights (poolEntry s) := by
  have place := fill_placement c ready facts
  have valid : (pointRegion ((layout c.cpu).work)).Valid := by
    simpa using point_valid c 0 (by decide)
  have inside (p : Word) (member : (pointRegion ((layout c.cpu).work)).Contains p) :
      (stackRegion c.cpu).Contains p :=
    point_inside c 0 (by decide) p (by simpa using member)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [place.1]
    exact c.oneValid
  · rw [place.2.1]
    exact valid
  · rw [place.1, place.2.1]
    exact fun p both => c.stackOne p ⟨inside p both.1, both.2⟩
  · intro j
    rw [place.1, place.2.2]
    apply ready.ctx.readable
    exact caller_region_read _ _ c.oneValid c.readOne _ _
      (by change 8*j.val+8 ≤ 48; have := j.isLt; omega)
  · intro j
    rw [place.2.1, place.2.2]
    apply ready.ctx.writable
    exact caller_region_write _ _ valid (fun p hit => c.writeStack p (inside p hit)) _ _
      (by change 8*j.val+8 ≤ 144; have := j.isLt; omega)

theorem loop_rights_invocation {base : Word} (c : Invocation base) {s : State}
    (ready : AtSelector base c.cpu s 8) {events : List InstructionObservation}
    (path : FamilyPath base s events (readyLoop s)) (a : SelectorPrepared s (predicates s) (readyLoop s)) :
    SelectionRights (readyLoop s) := by
  have aF := a.first.trans ready.args.first
  have aS := a.second.trans ready.args.second
  have aD := a.dst.trans ready.args.dst
  have aG := a.generic.trans (congrArg (· + 576#64) ready.args.work)
  have aT := a.doubled.trans (congrArg (· + 288#64) ready.args.work)
  have aZ := a.infinity.trans ready.args.work
  have valid (which : Candidate) : (copiedRegion (which.address (readyLoop s)) 18).Valid := by
    cases which <;> dsimp only [Candidate.address]
    · rw [aF]; exact c.sourceValid false
    · rw [aS]; exact c.sourceValid true
    · rw [aG]; exact point_valid c 576 (by decide)
    · rw [aT]; exact point_valid c 288 (by decide)
    · rw [aZ]; simpa using point_valid c 0 (by decide)
  have outValid : (copiedRegion (destination (readyLoop s)) 18).Valid := by
    rw [aD]; exact point_valid c 576 (by decide)
  have other (off : Nat) (fit : off+144 ≤ 576) :
      (pointRegion ((layout c.cpu).work+576#64)).Disjoint
        (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)) := by
    rw [show (576#64 : Word) = BitVec.ofNat 64 576 from rfl,point_slice,point_slice]
    intro p hit
    exact slices_disjoint _ (608+off) 144 (608+576) 144 c.stackValid (by omega)
      (by change _ ≤ 1424; decide) (by decide) (by decide) p ⟨hit.2,hit.1⟩
  refine ⟨valid,outValid,?_,?_,?_⟩
  · intro which
    cases which <;> dsimp only [Candidate.address] <;> rw [aD]
    · rw [aF]; exact .inr (fun p hit => c.stackSource false p ⟨point_inside c 576 (by decide) p hit.1,hit.2⟩)
    · rw [aS]; exact .inr (fun p hit => c.stackSource true p ⟨point_inside c 576 (by decide) p hit.1,hit.2⟩)
    · exact .inl aG.symm
    · right; rw [aT]; exact other 288 (by decide)
    · right; rw [aZ]; simpa using other 0 (by decide)
  · intro which j
    apply family_keeps_read path
    apply ready.ctx.readable
    refine caller_region_read _ _ (valid which) ?_ _ _
      (by change 8*j.val+8 ≤ 144; have := j.isLt; omega)
    intro p inside
    cases which <;> dsimp only [Candidate.address] at inside
    · rw [aF] at inside; exact c.readSource false p inside
    · rw [aS] at inside; exact c.readSource true p inside
    · rw [aG] at inside; exact c.readStack p (point_inside c 576 (by decide) p inside)
    · rw [aT] at inside; exact c.readStack p (point_inside c 288 (by decide) p inside)
    · rw [aZ] at inside; exact c.readStack p (point_inside c 0 (by decide) p (by simpa using inside))
  · intro j
    have before : s.mem.canWrite (destination (readyLoop s) + BitVec.ofNat 64 (8*j.val)) 8 = true := by
      rw [aD]
      apply ready.ctx.writable
      exact caller_region_write _ _ (point_valid c 576 (by decide))
        (fun p hit => c.writeStack p (point_inside c 576 (by decide) p hit)) _ _
        (by change 8*j.val+8 ≤ 144; have := j.isLt; omega)
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    rw [path.keeps_permissions]
    exact (allPerm_true_iff _ _ _ _).mp before i hi

end Crypto.BlsG1Add.Standard.ARM64
