import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVParseData
import Proofs.KzgComputeCells.RISCVImage

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.RISCV64
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.HMACSHA256 (disjoint_subsets)

structure ParseEntry (b : Buffers) (q : Request) (i : Fin q.cells.size)
    (stack : Region) (fixed : Region → Prop) (base : Address) (s : Crypto.RISCV64.CPU) : Prop where
  ready : b.Ready q
  raw : b.Payload q s.mem
  pc : s.pc = base
  image : ComputeCellsImage base s
  count : countWord s = 64#64
  countAlign : (countArea s).base.toNat % 8 = 0
  input : s.reg 10#5 = (b.cells.item 2048 i.val).base
  output : s.reg 12#5 = b.values.base
  room : 336 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  frame : ∀ p, (stackArea s).Contains p → stack.Contains p
  code : ∀ j, fixed (imageArea base j)
  pool : fixed (poolArea base)
  radix : fixed (radixArea base)
  word : fixed (countArea s)
  read : ∀ p, (ownership b stack fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stack fixed).exclusive p → s.mem.canWrite p 1 = true

namespace ParseEntry
variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {s : Crypto.RISCV64.CPU}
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

theorem shared (p : Address) (v : (scope base s 64).shared p) :
    (ownership b stack fixed).shared p := by
  rcases v with ⟨j,hit⟩|pool|radix|input|word
  · exact .inr ⟨_,h.code j,hit⟩
  · exact .inr ⟨_,h.pool,pool⟩
  · exact .inr ⟨_,h.radix,radix⟩
  · exact .inl ⟨b.cells.region,by simp [Buffers.shared],h.inside p input⟩
  · exact .inr ⟨_,h.word,word⟩

theorem grants : Delegated (ownership b stack fixed) (scope base s 64) := by
  constructor
  · exact fun p hit => .inl (h.shared p hit)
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
    countAlign := h.countAlign
    stackRoom := h.room
    stackAlign := h.aligned
    outputAlign := by rw [h.output];exact tmp.aligned
    outputValid := by rw [h.output_eq];exact tmp.valid
    inputValid := by rw [h.input_eq];exact h.ready.cells.validItem i.isLt
    stackOutput := disjoint_subsets space.stackStorage h.frame h.work
    returnAlign := h.link
    countValid := space.constantsValid _ h.word
    countRead := fun p v => h.read p (.inl (.inr ⟨_,h.word,v⟩))
    imageValid := fun j => space.constantsValid _ (h.code j)
    poolValid := space.constantsValid _ h.pool
    radixValid := space.constantsValid _ h.radix
    separated := fun p sh hit => space.apart p (h.shared p sh) (h.grants.exclusive p hit)
    poolRead := fun p v => h.read p (.inl (.inr ⟨_,h.pool,v⟩))
    radixRead := fun p v => h.read p (.inl (.inr ⟨_,h.radix,v⟩))
    stackRead := fun p v => h.read p (.inr (.inl (h.frame p v)))
    stackWrite := fun p v => h.write p (.inl (h.frame p v))
    outputWrite := fun p v => h.write p (.inr (.inl (h.work p v)))
    inputRead := fun p v =>
      h.read p (.inl (.inl ⟨b.cells.region,member,h.inside p v⟩))
    images := h.image.images
    executable := h.image.executable
    codeAlign := h.image.codeAlign
    poolAlign := h.image.poolAlign
    radixAlign := h.image.radixAlign
    radix := h.image.radix
    constants := h.image.constants
    inverse := h.image.inverse
  }

#print axioms grants
#print axioms parser
end ParseEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
