import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Temporary
import Proofs.KzgComputeChallenge.RISCVEncodeAdmission

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.RISCV64
open Crypto.Kzg.ComputeChallenge (Delegated)

structure EncodeEntry (b : Buffers) (q : Request)
    (stk : Region) (fixed : Region → Prop) (base : Address) (s : Crypto.RISCV64.CPU) : Prop where
  ready : b.Ready q
  pc : s.pc = base
  input : s.reg 10#5 = b.field.base
  dest : s.reg 11#5 = b.challenge
  align : (s.reg 2#5).toNat % 16 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  valid : (stackRegion s).Valid
  inside : ∀ p, (stackRegion s).Contains p → stk.Contains p
  loaded : ComputeImage base s
  constants : fixed (constantsRegion base)
  image : ∀ r, fixed (imageRegion base r)
  room : 368 ≤ (s.reg 2#5).toNat
  read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true

namespace EncodeEntry
variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
    {base : Address} {s : Crypto.RISCV64.CPU}
    (h : EncodeEntry b q stk fixed base s)
    (space : Allocation b q stk fixed)

include h

theorem input_area : inputRegion s = b.field := by rw [inputRegion,h.input]; rfl

theorem dest_area : outputRegion s = b.output := by rw [outputRegion,h.dest]; rfl

theorem field : b.field.Valid ∧ b.field.base.toNat % 8 = 0 ∧
    ∀ p, b.field.Contains p → b.scratch.Contains p :=
  h.ready.slices (List.mem_append_right _ (by simp [Buffers.localWrites]))

theorem delegate : Delegated (ownership b stk fixed) (scope base s) := by
  constructor
  · rintro p (⟨r,img⟩ | constants | input)
    · exact .inl (.inr ⟨_,(h.image r),img⟩)
    · exact .inl (.inr ⟨_,h.constants,constants⟩)
    · rw [h.input_area] at input
      exact .inr (.inr (.inl (h.field.2.2 p input)))
  · rintro p (out | st)
    · rw [h.dest_area] at out
      exact .inr (.inr out)
    · exact .inl (h.inside p st)

include space

theorem stack_input : (stackRegion s).Disjoint (inputRegion s) := by
  rw [h.input_area]
  exact fun p hit => space.stackStorage p ⟨h.inside p hit.1,h.field.2.2 p hit.2⟩

theorem stack_dest : (stackRegion s).Disjoint (outputRegion s) := by
  rw [h.dest_area]
  exact fun p hit => space.stackOutput p ⟨h.inside p hit.1,hit.2⟩

theorem dest_input : (outputRegion s).Disjoint (inputRegion s) := by
  rw [h.dest_area,h.input_area]
  exact fun p hit => space.separate p ⟨h.field.2.2 p hit.2,hit.1⟩

theorem separated : ∀ p, (scope base s).shared p → ¬(scope base s).exclusive p := by
  rintro p (⟨r,img⟩ | const | input) own
  · exact space.constantsApart _ ((h.image r)) p ((h.delegate).exclusive p own) img
  · exact space.constantsApart _ (h.constants) p ((h.delegate).exclusive p own) const
  · rcases own with dest | stack
    · exact h.dest_input space p ⟨dest,input⟩
    · exact h.stack_input space p ⟨stack,input⟩


def encoder (space : Allocation b q stk fixed) : Invocation base := by
  refine {
    cpu := s
    pc := h.pc
    inputValid := by rw [h.input_area]; exact h.field.1
    outputValid := by rw [h.dest_area]; exact space.output
    constantsValid := space.constantsValid _ (h.constants)
    stackValid := h.valid
    stackInput := h.stack_input space
    stackOutput := h.stack_dest space
    outputInput := h.dest_input space
    inputAlign := by rw [h.input_area]; exact h.field.2.1
    images := h.loaded.images
    fetchSuffix := h.loaded.fetchSuffix
    executable := h.loaded.executable
    imageAlign := h.loaded.imageAlign
    constantsAlign := h.loaded.constantsAlign
    constants := h.loaded.constants
    inverse := h.loaded.inverse
    imageValid := fun r => space.constantsValid _ ((h.image r))
    stackAlign := h.align
    returnAlign := h.link
    stackRoom := Nat.le_trans (by decide) h.room
    scopeSeparated := h.separated space
    readInput := by
      rw [h.input_area]
      exact fun p hp => h.read p (.inr (.inr (.inl (h.field.2.2 p hp))))
    readConstants := fun p hp => h.read p (.inl (.inr ⟨_,h.constants,hp⟩))
    readStack := fun p hp => h.read p (.inr (.inl (h.inside p hp)))
    writeStack := fun p hp => h.write p (.inl (h.inside p hp))
    writeOutput := by
      rw [h.dest_area]
      exact fun p hp => h.write p (.inr (.inr hp))
  }

#print axioms delegate
#print axioms encoder
end EncodeEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
