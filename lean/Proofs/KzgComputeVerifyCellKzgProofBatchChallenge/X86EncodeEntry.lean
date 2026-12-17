import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Temporary
import Proofs.KzgComputeChallenge.X86EncodeAdmission

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.X86_64
open Crypto.Kzg.ComputeChallenge (Delegated)

structure EncodeEntry (b : Buffers) (q : Request)
    (stk : Region) (fixed : Region → Prop) (base : Address) (auth : Authority) (s : X86.Cpu) : Prop where
  ready : b.Ready q
  pc : s.rip = base
  input : s.regs.get .rdi = b.field.base
  dest : s.regs.get .rsi = b.challenge
  align : (s.regs.get .rsp).toNat % 16 = 8
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  valid : (wideStack s).Valid
  inside : ∀ p, (wideStack s).Contains p → stk.Contains p
  loaded : ComputeImage base s auth
  constants : fixed (constantsRegion base)
  image : ∀ r, fixed (imageRegion base r)
  live : s.ms = none
  owned : ∀ p, (ownedStack s).Contains p → stk.Contains p
  ret : ∀ p, (linkageRegion s).Contains p → stk.Contains p
  read : ∀ p, (ownership b stk fixed).protected p → X86.canonical p = true ∧ auth.readable p
  write : ∀ p, (ownership b stk fixed).exclusive p → X86.canonical p = true ∧ auth.writable p

namespace EncodeEntry
variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
    {base : Address} {auth : Authority} {s : X86.Cpu}
    (h : EncodeEntry b q stk fixed base auth s)
    (space : Allocation b q stk fixed)

include h

theorem input_area : inputRegion s = b.field := by rw [inputRegion,h.input]; rfl

theorem dest_area : outputRegion s = b.output := by rw [outputRegion,h.dest]; rfl

theorem field : b.field.Valid ∧ b.field.base.toNat % 8 = 0 ∧
    ∀ p, b.field.Contains p → b.scratch.Contains p :=
  h.ready.slices (List.mem_append_right _ (by simp [Buffers.localWrites]))

theorem delegate : Delegated (ownership b stk fixed) (scope base s) := by
  constructor
  · rintro p (⟨r,img⟩ | constants | link | input)
    · exact .inl (.inr ⟨_,(h.image r),img⟩)
    · exact .inl (.inr ⟨_,h.constants,constants⟩)
    · exact .inr (.inl (h.ret p link))
    · rw [h.input_area] at input
      exact .inr (.inr (.inl (h.field.2.2 p input)))
  · rintro p (st | out)
    · exact .inl (h.owned p st)
    · rw [h.dest_area] at out
      exact .inr (.inr out)

include space

theorem stack_input : (wideStack s).Disjoint (inputRegion s) := by
  rw [h.input_area]
  exact fun p hit => space.stackStorage p ⟨h.inside p hit.1,h.field.2.2 p hit.2⟩

theorem stack_dest : (wideStack s).Disjoint (outputRegion s) := by
  rw [h.dest_area]
  exact fun p hit => space.stackOutput p ⟨h.inside p hit.1,hit.2⟩

theorem dest_input : (outputRegion s).Disjoint (inputRegion s) := by
  rw [h.dest_area,h.input_area]
  exact fun p hit => space.separate p ⟨h.field.2.2 p hit.2,hit.1⟩

theorem stack_off {r : Region} (hr : fixed r) : (wideStack s).Disjoint r :=
  fun p hit => space.constantsApart _ hr p (.inl (h.inside p hit.1)) hit.2

theorem dest_off {r : Region} (hr : fixed r) : (outputRegion s).Disjoint r := by
  rw [h.dest_area]
  exact fun p hit => space.constantsApart _ hr p (.inr (.inr hit.1)) hit.2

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
    constantAlign := h.loaded.constantAlign
    imageRights := h.loaded.imageRights
    modulusImage := h.loaded.modulusImage
    inverseImage := h.loaded.inverseImage
    live := h.live
    stackConstants := h.stack_off space h.constants
    outputConstants := h.dest_off space h.constants
    imageValid := fun r => space.constantsValid _ ((h.image r))
    stackAlign := h.align
    authority := auth
    stackImages := fun r => h.stack_off space (h.image r)
    outputImages := fun r => h.dest_off space (h.image r)
    returnCanonical := h.link
    readInput := by
      rw [h.input_area]
      exact fun p hp => h.read p (.inr (.inr (.inl (h.field.2.2 p hp))))
    readConstants := fun p hp => h.read p (.inl (.inr ⟨_,h.constants,hp⟩))
    readStack := fun p hp => h.read p (.inr (.inl (h.inside p hp)))
    writeStack := fun p hp => h.write p (.inl (h.owned p hp))
    writeOutput := by
      rw [h.dest_area]
      exact fun p hp => h.write p (.inr (.inr hp))
  }

#print axioms delegate
#print axioms encoder
end EncodeEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
