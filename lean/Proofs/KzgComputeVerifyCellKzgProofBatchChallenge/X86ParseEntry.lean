import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ParseData
import Proofs.KzgComputeCells.X86Image

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open Crypto.X86_64 (byteView)
open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.X86_64
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.HMACSHA256 (disjoint_subsets)

structure ParseEntry (b : Buffers) (q : Request) (i : Fin q.cells.size)
    (stack : Region) (fixed : Region → Prop) (base : Address) (auth : Authority) (s : X86.Cpu) : Prop where
  ready : b.Ready q
  raw : b.Payload q (byteView s.mem)
  pc : s.rip = base
  image : ComputeCellsImage base auth s
  count : countWord s = 64#64
  countAlign : (countArea s).base.toNat % 8 = 0
  input : s.regs.get .rdi = (b.cells.item 2048 i.val).base
  output : s.regs.get .rdx = b.values.base
  room : 200 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  frame : ∀ p, (stackArea s).Contains p → stack.Contains p
  live : s.ms = none
  immutable : ∀ r ∈ fixedRegions base s, fixed r ∨ r = linkArea s
  ret : ∀ p, (linkArea s).Contains p → stack.Contains p
  retValid : (linkArea s).Valid
  retApart : (stackArea s).Disjoint (linkArea s)
  read : ∀ p, (ownership b stack fixed).protected p → X86.canonical p = true ∧ auth.readable p
  write : ∀ p, (ownership b stack fixed).exclusive p → X86.canonical p = true ∧ auth.writable p

namespace ParseEntry
variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {auth : Authority} {s : X86.Cpu}
    (h : ParseEntry b q i stack fixed base auth s)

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
    · rcases h.immutable r hr with immutable|rfl
      · exact .inl (.inr ⟨_,immutable,hit⟩)
      · exact .inr (.inl (h.ret p hit))
  · rintro p (frame|out)
    · exact .inl (h.frame p frame)
    · exact .inr (.inl (h.work p out))

def parser (space : Allocation b q stack fixed) : PhysicalInvocation base := by
  have tmp : b.Temporary q b.values := h.ready.temporary (.inr rfl)
  have member : b.cells.region ∈ b.shared := by simp [Buffers.shared]
  exact {
    cpu := s
    n := 64
    pc := h.pc
    count := h.count
    countAlign := h.countAlign
    stackRoom := h.room
    stackAlign := h.aligned
    outputAlign := by rw [h.output];exact tmp.aligned
    outputValid := by rw [h.output_eq];exact tmp.valid
    inputValid := by rw [h.input_eq];exact h.ready.cells.validItem i.isLt
    stackOutput := disjoint_subsets space.stackStorage h.frame h.work
    live := h.live
    stackInput := disjoint_subsets (space.stackInput _ member) h.frame h.inside
    outputInput := disjoint_subsets (space.independent _ member).1 h.work h.inside
    fixedValid := by
      intro r hr
      rcases h.immutable r hr with ok|rfl
      · exact space.constantsValid _ ok
      · exact h.retValid
    linkCanonical := h.link
    authority := auth
    stackFixed := by
      intro r hr
      rcases h.immutable r hr with ok|rfl
      · exact fun p hit => space.constantsApart _ ok p (.inl (h.frame p hit.1)) hit.2
      · exact h.retApart
    outputFixed := by
      intro r hr
      rcases h.immutable r hr with ok|rfl
      · exact fun p hit => space.constantsApart _ ok p (.inr (.inl (h.work p hit.1))) hit.2
      · exact fun p hit => space.stackStorage p ⟨h.ret p hit.2,h.work p hit.1⟩
    readable := fun p v => h.read p (h.grants.protects p (v.elim Or.inl (fun a => .inr (.inl a))))
    writable := fun p v => h.write p (h.grants.exclusive p v)
    image := h.image.image
    codeExec := h.image.codeExec
    radixAlign := h.image.radixAlign
    poolAlign := h.image.poolAlign
    radixImage := h.image.radixImage
    modulusImage := h.image.modulusImage
    inverseImage := h.image.inverseImage
  }

#print axioms grants
#print axioms parser
end ParseEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
