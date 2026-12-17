import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.PointItem
import Proofs.KzgComputeChallenge.ARMAdmission

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Crypto.Baseline (Address Region Authority)
open Crypto.KzgValidateG1.ARM64 hiding Address
open Crypto.Kzg.ComputeChallenge (Delegated stack_child)
open Crypto.BlsFp12Mul.ARM64 (view restrict_byte_write restrict_byte_read)
open Crypto.BlsKeyValidatePoint.ARM64 (ImmutablePool SubgroupStatic ParserResources)

structure PointEntry (b : Buffers) (q : Request) (x : PointItem q)
    (stk : Region) (fixed : Region → Prop) (base : Address) (s : Arm64.State) : Prop where
  ready : b.Ready q
  raw : b.Payload q s.mem
  pc : s.pc = base
  image : ComputeChallengeImage base (view (scopeAt base s) s)
  input : s.readReg64 .x0 = (x.input b).base
  point : s.readReg64 .x1 = b.point.base
  room : 2736 ≤ (s.sp).toNat
  align : (s.sp).toNat % 16 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  frame : ∀ p, (Crypto.KzgValidateG1.ARM64.stack s).Contains p → stk.Contains p
  covered : ∀ p, (scopeAt base s).shared p → ¬(Crypto.BlsG1Uncompress.ARM64.input s).Contains p →
    ∃ r, fixed r ∧ r.Contains p
  live : s.status = .Running
  read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true

namespace PointEntry
variable {b : Buffers} {q : Request} {x : PointItem q} {stk : Region}
    {fixed : Region → Prop} {base : Address} {s : Arm64.State}
    (h : PointEntry b q x stk fixed base s) (space : Allocation b q stk fixed)

include h

theorem input_area : Crypto.BlsG1Uncompress.ARM64.input s = x.input b := by
  change (⟨s.readReg64 .x0,48⟩ : Region) = _
  rw [h.input]
  cases x <;> rfl

theorem output_area : output s = b.point := by
  change (⟨s.readReg64 .x1,144⟩ : Region) = _
  rw [h.point]
  rfl

theorem key_shared (p : Address) (hit : (Crypto.BlsG1Uncompress.ARM64.input s).Contains p) :
    (ownership b stk fixed).shared p :=
  .inl (x.shared h.ready.toValid p (h.input_area ▸ hit))

theorem point_inside (p : Address) (hit : (output s).Contains p) : b.scratch.Contains p :=
  (h.ready.temporary (r := b.point) (.inl rfl)).inside p (h.output_area ▸ hit)

theorem classify (p : Address) (hit : (scopeAt base s).shared p) :
    (ownership b stk fixed).shared p := by
  by_cases input : (Crypto.BlsG1Uncompress.ARM64.input s).Contains p
  · exact (h.key_shared p input)
  exact .inr (h.covered p hit input)

theorem grants : Delegated (ownership b stk fixed) (scopeAt base s) := by
  constructor
  · exact fun p hit => .inl (h.classify p hit)
  · rintro p (st|out)
    · exact .inl (h.frame p st)
    · exact .inr (.inl (h.point_inside p out))

include space

theorem stack_point : (Crypto.KzgValidateG1.ARM64.stack s).Disjoint (output s) :=
  Crypto.HMACSHA256.disjoint_subsets space.stackStorage h.frame h.point_inside

theorem apart (p : Address) (owned : (scopeAt base s).exclusive p) : ¬(scopeAt base s).shared p := by
  intro hit
  exact space.apart p (h.classify p hit) (h.grants.exclusive p owned)

theorem validation_resources :
    Resources base (view (scopeAt base s) s) := by
  let v := view (scopeAt base s) s
  let addr := base
  let sc := scopeAt addr s
  have image := h.image
  have route := h.grants
  have access (p : Address) (held : sc.protected p) : v.mem.canRead p 1 = true :=
    restrict_byte_read held (h.read p (route.protects p held))
  have write (p : Address) (held : sc.exclusive p) : v.mem.canWrite p 1 = true :=
    restrict_byte_write held (h.write p (route.exclusive p held))
  have inside : ∀ p, (Crypto.BlsKeyValidatePoint.ARM64.stack v).Contains p → (stack s).Contains p := by
    have fits := stack_child (used := 0) (depth := 2640) h.room (by decide)
    simp only [BitVec.sub_zero] at fits
    exact fits
  have apart (p : Address) (hit : (Crypto.BlsKeyValidatePoint.ARM64.stack v).Contains p) :
      ¬sc.shared p := h.apart space p (.inl (inside p hit))
  have pool (r : Region) (valid : r.Valid) (shared : ∀ p, r.Contains p → sc.shared p) :
      ImmutablePool v r :=
    ⟨valid,fun p hit => apart p hit.1 (shared p hit.2),
      fun p hit => access p (.inl (shared p hit))⟩
  have parser : ParserResources (pointBase addr) v := by
    refine {
      stackAvailable := Nat.le_trans (by decide : 2640 ≤ 2736) h.room
      alignedStack := by
        change s.spAligned = true
        simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align]
      alignedInput := by
        change (Crypto.BlsG1Uncompress.ARM64.input s).base.toNat % 8 = 0
        rw [h.input_area]
        exact x.align h.ready.toValid
      inputValid := by
        change (Crypto.BlsG1Uncompress.ARM64.input s).Valid
        rw [h.input_area]
        exact x.valid h.ready.toValid
      stackInput := fun p hit => apart p hit.1 (.inr (.inl hit.2))
      stackCode := fun i p hit => apart p hit.1 (.inr (.inr (.inr (.inl ⟨i,hit.2⟩))))
      stackLiteral := fun i p hit => apart p hit.1 (.inr (.inr (.inr (.inr (.inl ⟨i,hit.2⟩)))))
      inputRead := fun p hit => access p (.inl (.inr (.inl hit)))
      stackRead := fun p hit => access p (.inr (.inl (inside p hit)))
      stackWrite := fun p hit => write p (.inl (inside p hit))
      literalRead := fun i p hit => access p (.inl (.inr (.inr (.inr (.inr (.inl ⟨i,hit⟩))))))
      alignedEntry := image.parser.alignedEntry
      alignedLink := image.parser.alignedLink
      codeValid := image.parser.codeValid
      literalValid := image.parser.literalValid
      literalAligned := image.parser.literalAligned
      loaded := image.parser.loaded
      literals := image.parser.literals
    }
  have group : SubgroupStatic (pointBase addr) v := by
    refine {
      aligned := image.subgroup.aligned
      code := image.subgroup.code
      codeValid := image.subgroup.codeValid
      footprintValid := image.subgroup.footprintValid
      doublesValue := image.subgroup.doublesValue
      addsValue := image.subgroup.addsValue
      doubleInverse := image.subgroup.doubleInverse
      addInverse := image.subgroup.addInverse
      oneValue := image.subgroup.oneValue
      productValue := image.subgroup.productValue
      productInverse := image.subgroup.productInverse
      sumValue := image.subgroup.sumValue
      sumAligned := image.subgroup.sumAligned
      betaValue := image.subgroup.betaValue
      betaAligned := image.subgroup.betaAligned
      scalarValue := image.subgroup.scalarValue
      codeAway := fun op p z => apart p z.1 (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,z.2⟩))))))
      footprintAway := fun op p z => apart p z.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,z.2⟩)))))))
      doubles := fun op => pool _ (image.subgroup.doublesValid op) (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,hit⟩)))))))))
      adds := fun op => pool _ (image.subgroup.addsValid op) (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,hit⟩))))))))))
      one := pool _ image.subgroup.oneValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))))))
      product := pool _ image.subgroup.productValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))))))
      sum := pool _ image.subgroup.sumValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))))))))
      beta := pool _ image.subgroup.betaValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))))))))
      scalar := pool _ image.subgroup.scalarValid (fun p hit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hit))))))))))))))
    }
  have valid : (output s).Valid := by rw [h.output_area]; exact (h.ready.temporary (.inl rfl)).valid
  have aligned : (output s).base.toNat % 8 = 0 := by rw [h.output_area]; exact (h.ready.temporary (.inl rfl)).aligned
  refine ⟨h.pc,h.live,image.outerImage,image.pointImage,image.entryAligned,h.link,h.room,
    fun p st => h.apart space p (.inl st),
    fun p st => access p (.inr (.inl st)),fun p st => write p (.inl st),valid,aligned,
    ?_,fun p hit => write p (.inr hit),parser,group⟩
  intro p hit
  rintro (shared | st)
  · exact h.apart space p (.inr hit) shared
  · exact h.stack_point space p ⟨st,hit⟩

def validationCall : Crypto.KzgValidateG1.ARM64.Call base :=
  ⟨s,h.validation_resources space⟩

#print axioms validation_resources
#print axioms validationCall
end PointEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
