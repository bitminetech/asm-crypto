import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMParseData
import Proofs.KzgComputeCells.ARMImage

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.ARM64
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.HMACSHA256 (disjoint_subsets)

structure ParseEntry (b : Buffers) (q : Request) (i : Fin q.cells.size)
    (stack : Region) (fixed : Region → Prop) (base : Address) (s : Arm64.State) : Prop where
  ready : b.Ready q
  raw : b.Payload q s.mem
  pc : s.pc = base
  image : ComputeCellsImage base s
  count : countWord s = 64#64
  countAlign : (countArea s).base.toNat % 8 = 0
  input : s.readReg64 .x0 = (b.cells.item 2048 i.val).base
  output : s.readReg64 .x2 = b.values.base
  room : 224 ≤ (s.sp).toNat
  aligned : (s.sp).toNat % 16 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  frame : ∀ p, (frameArea s).Contains p → stack.Contains p
  live : s.status = .Running
  immutable : ∀ r ∈ fixedRegions base s, fixed r
  read : ∀ p, (ownership b stack fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stack fixed).exclusive p → s.mem.canWrite p 1 = true

namespace ParseEntry
variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {s : Arm64.State}
    (h : ParseEntry b q i stack fixed base s)

include h

theorem input_eq : inputArea s 64 = b.cells.item 2048 i.val := by
  rw [inputArea,h.input]
  rfl

theorem output_eq : outputArea s 64 = b.values := by
  rw [outputArea,h.output]
  rfl

theorem inside : ∀ p, (inputArea s 64).Contains p → b.cells.region.Contains p := by
  rw [h.input_eq]
  exact h.ready.cells.item_inside i.isLt

theorem work : ∀ p, (outputArea s 64).Contains p → b.scratch.Contains p := by
  rw [h.output_eq]
  exact (h.ready.temporary (.inr rfl)).inside

theorem grants : Delegated (ownership b stack fixed) (scope base s 64) := by
  constructor
  · rintro p (input|⟨r,hr,hit⟩)
    · exact .inl (.inl ⟨b.cells.region,by simp [Buffers.shared],h.inside p input⟩)
    · exact .inl (.inr ⟨_,h.immutable r hr,hit⟩)
  · rintro p (frame|out)
    · exact .inl (h.frame p frame)
    · exact .inr (.inl (h.work p out))

def parser (space : Allocation b q stack fixed) : Invocation base := by
  have tmp : b.Temporary q b.values := h.ready.temporary (.inr rfl)
  have member : b.cells.region ∈ b.shared := by simp [Buffers.shared]
  exact {
    cpu := s
    n := 64
    pc := h.pc
    count := h.count
    countAligned := h.countAlign
    stackSpace := h.room
    stackAligned := h.aligned
    outputAligned := by rw [h.output];exact tmp.aligned
    outputValid := by rw [h.output_eq];exact tmp.valid
    inputValid := by rw [h.input_eq];exact h.ready.cells.validItem i.isLt
    stackOutput := disjoint_subsets space.stackStorage h.frame h.work
    live := h.live
    stackInput := disjoint_subsets (space.stackInput _ member) h.frame h.inside
    outputInput := disjoint_subsets (space.independent _ member).1 h.work h.inside
    fixedValid := by
      intro r hr
      exact space.constantsValid _ (h.immutable r hr)
    linkAligned := h.link
    stackFixed := fun r hr p hit =>
      space.constantsApart _ (h.immutable r hr) p (.inl (h.frame p hit.1)) hit.2
    outputFixed := fun r hr p hit =>
      space.constantsApart _ (h.immutable r hr) p (.inr (.inl (h.work p hit.1))) hit.2
    fixedReadable := fun r hr p hit => h.read p (.inl (.inr ⟨_,h.immutable r hr,hit⟩))
    stackReadable := fun p v => h.read p (.inr (.inl (h.frame p v)))
    stackWritable := fun p v => h.write p (.inl (h.frame p v))
    outputWritable := fun p v => h.write p (.inr (.inl (h.work p v)))
    inputReadable := fun p v =>
      h.read p (.inl (.inl ⟨b.cells.region,member,h.inside p v⟩))
    loaded := h.image.loaded
    modulusAligned := h.image.modulusAligned
    radixAligned := h.image.radixAligned
    radixMatch := h.image.radixMatch
    constantsMatch := h.image.constantsMatch
    inverseMatch := h.image.inverseMatch
  }

#print axioms grants
#print axioms parser
end ParseEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
