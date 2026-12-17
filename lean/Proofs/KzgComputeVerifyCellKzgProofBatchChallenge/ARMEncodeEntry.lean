import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Temporary
import Proofs.KzgComputeChallenge.ARMEncodeAdmission

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.ARM64
open Crypto.Kzg.ComputeChallenge (Delegated)

structure EncodeEntry (b : Buffers) (q : Request)
    (stk : Region) (fixed : Region → Prop) (base : Address) (s : Arm64.State) : Prop where
  ready : b.Ready q
  pc : s.pc = base
  input : s.readReg64 .x0 = b.field.base
  dest : s.readReg64 .x1 = b.challenge
  align : (s.sp).toNat % 16 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  valid : (stackRegion s).Valid
  inside : ∀ p, (stackRegion s).Contains p → stk.Contains p
  loaded : ComputeImage base s
  constants : fixed (constantsRegion base)
  code : fixed (codeRegion base)
  canonical : fixed (canonicalRegion base)
  multiply : fixed (multiplyRegion base)
  live : s.status = .Running
  read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true

namespace EncodeEntry
variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
    {base : Address} {s : Arm64.State}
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
  · rintro p (code | canonical | multiply | constants | input)
    · exact .inl (.inr ⟨_,h.code,code⟩)
    · exact .inl (.inr ⟨_,h.canonical,canonical⟩)
    · exact .inl (.inr ⟨_,h.multiply,multiply⟩)
    · exact .inl (.inr ⟨_,h.constants,constants⟩)
    · rw [h.input_area] at input
      exact .inr (.inr (.inl (h.field.2.2 p input)))
  · rintro p (st | out)
    · exact .inl (h.inside p st)
    · rw [h.dest_area] at out
      exact .inr (.inr out)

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

theorem stack_off {r : Region} (hr : fixed r) : (stackRegion s).Disjoint r :=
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
    inputAligned := by rw [h.input_area]; exact h.field.2.1
    image := h.loaded.image
    canonicalImage := h.loaded.canonicalImage
    multiplyImage := h.loaded.multiplyImage
    constantAligned := h.loaded.constantAligned
    constantsMatch := h.loaded.constantsMatch
    inverseMatch := h.loaded.inverseMatch
    live := h.live
    stackConstants := h.stack_off space h.constants
    outputConstants := h.dest_off space h.constants
    returnAligned := h.link
    stackAligned := by simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align]
    codeValid := space.constantsValid _ (h.code)
    stackCode := h.stack_off space h.code
    outputCode := h.dest_off space h.code
    canonicalValid := space.constantsValid _ (h.canonical)
    stackCanonical := h.stack_off space h.canonical
    outputCanonical := h.dest_off space h.canonical
    multiplyValid := space.constantsValid _ (h.multiply)
    stackMultiply := h.stack_off space h.multiply
    outputMultiply := h.dest_off space h.multiply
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
