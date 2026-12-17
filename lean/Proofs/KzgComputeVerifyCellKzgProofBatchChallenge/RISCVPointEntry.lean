import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.PointItem
import Proofs.KzgComputeChallenge.RISCVAdmission

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.Baseline (Address Region Authority)
open Crypto.KzgValidateG1.RISCV64
open Crypto.Kzg.ComputeChallenge (Delegated stack_child)
open Crypto.RISCV64.SailPort

structure PointEntry (b : Buffers) (q : Request) (x : PointItem q)
    (stk : Region) (fixed : Region → Prop) (base : Address) (s : Crypto.RISCV64.CPU) : Prop where
  ready : b.Ready q
  raw : b.Payload q s.mem
  pc : s.pc = base
  image : ComputeChallengeImage base s
  input : s.reg 10#5 = (x.input b).base
  point : s.reg 11#5 = b.point.base
  room : 2880 ≤ (s.reg 2#5).toNat
  align : (s.reg 2#5).toNat % 16 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  frame : ∀ p, (Crypto.KzgValidateG1.RISCV64.fullStack s).Contains p → stk.Contains p
  covered : ∀ p, (scopeAt base s).shared p → ¬(Crypto.BlsKeyValidatePoint.RISCV64.callerInput s).Contains p →
    ∃ r, fixed r ∧ r.Contains p
  read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true

namespace PointEntry
variable {b : Buffers} {q : Request} {x : PointItem q} {stk : Region}
    {fixed : Region → Prop} {base : Address} {s : Crypto.RISCV64.CPU}
    (h : PointEntry b q x stk fixed base s) (space : Allocation b q stk fixed)

include h

theorem input_area : Crypto.BlsKeyValidatePoint.RISCV64.callerInput s = x.input b := by
  change (⟨s.reg 10#5,48⟩ : Region) = _
  rw [h.input]
  cases x <;> rfl

theorem output_area : output s = b.point := by
  change (⟨s.reg 11#5,144⟩ : Region) = _
  rw [h.point]
  rfl

theorem key_shared (p : Address) (hit : (Crypto.BlsKeyValidatePoint.RISCV64.callerInput s).Contains p) :
    (ownership b stk fixed).shared p :=
  .inl (x.shared h.ready.toValid p (h.input_area ▸ hit))

theorem point_inside (p : Address) (hit : (output s).Contains p) : b.scratch.Contains p :=
  (h.ready.temporary (r := b.point) (.inl rfl)).inside p (h.output_area ▸ hit)

theorem classify (p : Address) (hit : (scopeAt base s).shared p) :
    (ownership b stk fixed).shared p := by
  by_cases input : (Crypto.BlsKeyValidatePoint.RISCV64.callerInput s).Contains p
  · exact (h.key_shared p input)
  exact .inr (h.covered p hit input)

theorem grants : Delegated (ownership b stk fixed) (scopeAt base s) := by
  constructor
  · exact fun p hit => .inl (h.classify p hit)
  · rintro p (st|out)
    · exact .inl (h.frame p st)
    · exact .inr (.inl (h.point_inside p out))

include space

theorem stack_point : (Crypto.KzgValidateG1.RISCV64.fullStack s).Disjoint (output s) :=
  Crypto.HMACSHA256.disjoint_subsets space.stackStorage h.frame h.point_inside

theorem apart (p : Address) (owned : (scopeAt base s).exclusive p) : ¬(scopeAt base s).shared p := by
  intro hit
  exact space.apart p (h.classify p hit) (h.grants.exclusive p owned)


variable (ram : ∀ p, (ownership b stk fixed).protected p → RAMWindow p 1)
include ram

theorem validation_resources :
    Crypto.KzgValidateG1.RISCV64.Resources base s := by
  have image := h.image
  have route := h.grants
  refine {
    link := h.link
    ram := fun p hit => ram p (route.protects p hit)
    readLiteral := fun p hit => h.read p (route.protects p (.inl (.inl (.inr hit))))
    readInput := fun p hit => h.read p (.inl (h.key_shared p hit))
    readStack := fun p hit => h.read p (.inr (route.exclusive p (.inl hit)))
    writeStack := fun p hit => h.write p (route.exclusive p (.inl hit))
    writeOutput := fun p hit => h.write p (route.exclusive p (.inr hit))
    room := h.room
    stackAlign := h.align
    inputAlign := by rw [h.input_area]; exact x.align h.ready.toValid
    outputAlign := by rw [h.output_area]; exact (h.ready.temporary (.inl rfl)).aligned
    inputValid := by rw [h.input_area]; exact x.valid h.ready.toValid
    outputValid := by rw [h.output_area]; exact (h.ready.temporary (.inl rfl)).valid
    stackOutput := h.stack_point space
    separated := h.apart space
    literalValid := image.literalValid
    literal := image.literal
    wrapper := image.wrapper
    wrapperSuffix := image.wrapperSuffix
    placement := image.placement
    aligned := image.aligned
    point := image.point
    pointSuffix := image.pointSuffix
    pointPlace := image.pointPlace
    parser := image.parser
    subgroup := image.subgroup
  }

def validationCall
    (m : Machine) (board : ScalarBoard m) (initial : StateAgrees m s) :
    Crypto.KzgValidateG1.RISCV64.Call base :=
  ⟨s,m,h.pc,h.validation_resources space ram,board,initial⟩

#print axioms validation_resources
#print axioms validationCall
end PointEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
