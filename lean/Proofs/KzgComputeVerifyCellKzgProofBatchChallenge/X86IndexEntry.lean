import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.IndexInput
import Proofs.KzgCellIndices.X86Baseline

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (DataPermitted loaded)

open Crypto.Baseline (Address Region)
open Crypto.KzgCellIndices (indicesRegion)
open Crypto.KzgCellIndices.X86_64
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Reference.KzgCellIndices (check check_number_upstream)

structure IndexEntry (b : Buffers) (q : Request) (stack : Region) (fixed : Region → Prop)
    (base : Address) (s : Cpu) : Prop where
  ready : b.Ready q
  raw : b.Payload q (byteView s.mem)
  pc : s.rip = base
  code : fixed ⟨base,39⟩
  input : s.regs.get .rdi = b.cellIndices.data
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  count : loadedCount s = BitVec.ofNat 64 q.n
  countAligned : (s.regs.get .rsi).toNat % 8 = 0
  countValid : (countRegion s).Valid
  countStack : ∀ p, (countRegion s).Contains p → stack.Contains p
  retValid : (returnRegion s).Valid
  returnStack : ∀ p, (returnRegion s).Contains p → stack.Contains p
  image : loaded instructions base s

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : Cpu}

namespace IndexEntry

theorem count_eq (a : IndexEntry b q stack fixed base s) : inputCount s = q.n := by
  apply a.ready.count
  exact a.count

theorem decode (a : IndexEntry b q stack fixed base s) :
    publicInput s = indexBytes q.cellIndices := by
  rw [publicInput,a.count_eq,a.input]
  have eq : s.mem.readSize .q = (byteView s.mem).read64 := funext (byteView_read64 _)
  rw [eq]
  exact a.raw.indices a.ready

theorem grants (a : IndexEntry b q stack fixed base s) :
    Delegated (ownership b stack fixed) (scope base s) := by
  constructor
  · rintro p (code|ret|head|data)
    · exact .inl (.inr ⟨_,a.code,code⟩)
    · exact .inr (.inl (a.returnStack p ret))
    · exact .inr (.inl (a.countStack p head))
    · rw [a.input,a.count_eq] at data
      exact .inl (.inl ⟨b.cellIndices.region,by simp [Buffers.shared],a.ready.extent.2 p data⟩)
  · exact fun _ bad => False.elim bad

structure Access (s : Cpu) (b : Buffers) (stack : Region) (fixed : Region → Prop)
    (base : Address) (auth : Authority) : Prop where
  executable : ∀ j < Crypto.Keccak256.byteLength instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ auth.executable (base + BitVec.ofNat 64 j)
  count : DataPermitted auth ⟨false,s.regs.get .rsi,8⟩
  ret : DataPermitted auth ⟨false,s.regs.get .rsp,8⟩
  read : ∀ p, (ownership b stack fixed).protected p → canonical p = true ∧ auth.readable p

def call (a : IndexEntry b q stack fixed base s) (space : Allocation b q stack fixed)
    (auth : Authority) (rights : Access s b stack fixed base auth)
    : Invocation base where
  cpu := s
  pc := a.pc
  codeValid := space.constantsValid _ a.code
  stackAligned := a.aligned
  aligned := fun _ => by rw [a.input];exact a.ready.cellIndices.alignedData
  extent := by rw [a.input,a.count_eq];exact a.ready.extent.1
  live := a.live
  authority := auth
  image := a.image
  executable := rights.executable
  countAligned := a.countAligned
  countValid := a.countValid
  countReadable := rights.count
  inputReadable := fun p h => rights.read p (a.grants.shared p (.inr (.inr (.inr h))))
  retValid := a.retValid
  retReadable := rights.ret
  link := a.link

theorem status (a : IndexEntry b q stack fixed base s) (space : Allocation b q stack fixed)
     (auth : Authority) (rights : Access s b stack fixed base auth) {out : Cpu} (r : Result (a.call space auth rights) out) :
    out.regs.get .rax = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number := by
  rw [r.value,check_number_upstream,← a.decode]
  rfl

#print axioms grants
#print axioms call
#print axioms status
end IndexEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
