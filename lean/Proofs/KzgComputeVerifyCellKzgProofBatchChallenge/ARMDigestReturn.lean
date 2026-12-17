import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestHeld
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def DigestAt (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry) (s : State) :=
  toLE 32 (readLimbs s.mem b.field.base).value = CellChallenge.referenceBytes q.commitments entries

theorem DigestAt.transfer (h : DigestAt b q entries s) (ready : b.Ready q)
    (same : Same s.mem u.mem b.field) : DigestAt b q entries u := by
  have valid := (ready.inside b.field (by simp)).1
  have eq : readLimbs u.mem b.field.base = readLimbs s.mem b.field.base := by
    have first := same.first valid (by change 8 ≤ 32;decide)
    have word (i : Nat) (hi : i + 8 ≤ 32) := same.word valid i hi
    unfold readLimbs
    rw [first,word 8 (by decide),word 16 (by decide),word 24 (by decide)]
  unfold DigestAt
  rw [eq]
  exact h

theorem Coupled.digest (c : Coupled (ownership b stk fixed) s u)
    (ready : b.Ready q) (h : DigestAt b q entries s) : DigestAt b q entries u :=
  h.transfer ready fun p hit => c.cell p (.inr (.inr (.inl ((ready.inside b.field (by simp)).2 p hit))))


structure ToEncode (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (s : State) : Prop where
  transcript : Transcript b q entries
  site : Located base .encodeArgs s
  dest : s.readReg64 .x24 = b.request.base
  result : s.readReg64 .x25 = b.challenge
  digest : DigestAt b q entries s

theorem Hashed.advance (a : Active r x) (h : Hashed base b q entries x.cpu) (tick : Nat) :
    ∃ y, Leg r tick x (record (StatusSite.hash.events base r.top 0)) y ∧
      ToEncode base b q entries y.cpu := by
  have path := StatusSite.hash.checked a.context h.located
  obtain ⟨_,dest,same,_,_,_⟩ := StatusSite.hash.step h.located
  obtain ⟨y,seg,active,c⟩ := a.execute tick path same.stack
  rw [a.level,h.status] at seg
  rw [h.status] at dest
  refine ⟨y,Leg.wrap seg active ((same.held r.start b).trans (c.held r.entry)),
    h.transcript,c.pc.trans dest,?_,?_,?_⟩
  · rw [c.regs,StatusSite.hash.jumped h.located]
    exact h.dest
  · rw [c.regs,StatusSite.hash.jumped h.located]
    exact h.result
  · apply c.digest h.transcript.ready
    unfold DigestAt
    rw [same.memory]
    exact h.bytes

#print axioms DigestAt.transfer
#print axioms Hashed.advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
