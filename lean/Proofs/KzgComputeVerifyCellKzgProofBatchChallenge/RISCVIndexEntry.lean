import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.IndexInput
import Proofs.KzgCellIndices.RISCV64Baseline

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)

open Crypto.Baseline (Address Region)
open Crypto.KzgCellIndices (indicesRegion)
open Crypto.KzgCellIndices.RISCV64
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Reference.KzgCellIndices (check check_number_upstream)

structure IndexEntry (b : Buffers) (q : Request) (stack : Region) (fixed : Region → Prop)
    (base : Address) (s : CPU) : Prop where
  ready : b.Ready q
  raw : b.Payload q s.mem
  pc : s.pc = base
  code : fixed ⟨base,32⟩
  input : s.reg 10 = b.cellIndices.data
  aligned : (s.reg 2).toNat % 16 = 0
  link : (s.reg 1).toNat % 2 = 0
  image : loaded instructions base s
  executable : CodeGrants instructions base s
  countAddress : s.reg 11 = b.indexCount.base
  prepared : b.Prepared q s.mem
  read : ∀ p, (ownership b stack fixed).protected p → s.mem.canRead p 1 = true

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : CPU}

namespace IndexEntry

theorem count_eq (a : IndexEntry b q stack fixed base s) : inputCount s = q.n := by
  apply a.ready.count
  rw [loadedCount,a.countAddress]
  exact a.prepared.counts.2

theorem decode (a : IndexEntry b q stack fixed base s) :
    publicInput s = indexBytes q.cellIndices := by
  rw [publicInput,a.count_eq,a.input]
  exact a.raw.indices a.ready

theorem grants (a : IndexEntry b q stack fixed base s) :
    Delegated (ownership b stack fixed) (scope base s) := by
  constructor
  · rintro p (code|head|data)
    · exact .inl (.inr ⟨_,a.code,code⟩)
    · unfold countRegion at head
      rw [a.countAddress] at head
      exact .inr (.inr (.inl (a.ready.indexCount.2.2 p head)))
    · rw [a.input,a.count_eq] at data
      exact .inl (.inl ⟨b.cellIndices.region,by simp [Buffers.shared],a.ready.extent.2 p data⟩)
  · exact fun _ bad => False.elim bad

def call (a : IndexEntry b q stack fixed base s) (space : Allocation b q stack fixed)
    : Invocation base where
  cpu := s
  pc := a.pc
  codeValid := space.constantsValid _ a.code
  stackAligned := a.aligned
  aligned := fun _ => by rw [a.input];exact a.ready.cellIndices.alignedData
  extent := by rw [a.input,a.count_eq];exact a.ready.extent.1
  image := a.image
  executable := a.executable
  link := a.link
  countAligned := by rw [a.countAddress];exact a.ready.indexCount.2.1
  countValid := by rw [countRegion,a.countAddress];exact a.ready.indexCount.1
  countReadable := fun p h => a.read p (a.grants.shared p (.inr (.inl h)))
  inputReadable := fun p h => a.read p (a.grants.shared p (.inr (.inr h)))

theorem status (a : IndexEntry b q stack fixed base s) (space : Allocation b q stack fixed)
     {out : CPU} (r : Result (a.call space) out) :
    out.reg 10 = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number := by
  rw [r.value,check_number_upstream,← a.decode]
  rfl

#print axioms grants
#print axioms call
#print axioms status
end IndexEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
