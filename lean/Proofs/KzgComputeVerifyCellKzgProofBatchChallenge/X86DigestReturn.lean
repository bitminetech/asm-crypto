import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestHeld
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image}
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def DigestAt (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry) (s : Cpu) :=
  toLE 32 (readLimbs s.mem b.field.base).value = CellChallenge.referenceBytes q.commitments entries

theorem DigestAt.transfer (h : DigestAt b q entries s) (ready : b.Ready q)
    (same : Same (byteView s.mem) (byteView u.mem) b.field) : DigestAt b q entries u := by
  have valid := (ready.inside b.field (by simp)).1
  have eq : readLimbs u.mem b.field.base = readLimbs s.mem b.field.base := by
    have first := same.first valid (by change 8 ≤ 32;decide)
    have word (i : Nat) (hi : i + 8 ≤ 32) := same.word valid i hi
    unfold readLimbs
    dsimp only

    rw [first,word 8 (by decide),word 16 (by decide),word 24 (by decide)]
  unfold DigestAt
  rw [eq]
  exact h

theorem Coupled.digest (c : Coupled (ownership b stk fixed) s u)
    (ready : b.Ready q) (h : DigestAt b q entries s) : DigestAt b q entries u :=
  h.transfer ready fun p hit => c.cell p (.inr (.inr (.inl ((ready.inside b.field (by simp)).2 p hit))))


theorem Active.result_ptr (a : Active r x) :
    x.cpu.mem.readSize .q (x.cpu.regs.get .rsp + 80#64) = b.challenge := by
  have eq := a.carried.image _ r.entry.arg
  have word := eq.first (r.entry.regions.constantsValid _ r.entry.arg) (Nat.le_refl _)
  simp only [resultSlot,← byteView_read64] at word
  rw [a.level,Runtime.top,show r.start.regs.get .rsp - 72#64 + 80#64 =
    r.start.regs.get .rsp + 8#64 by bv_omega]
  exact word.trans r.entry.result

structure ToEncode (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (s : Cpu) : Prop where
  transcript : Transcript b q entries
  site : Located base .encodeArgs s
  dest : s.regs.get .r15 = b.request.base
  result : s.mem.readSize .q (s.regs.get .rsp + 80#64) = b.challenge
  digest : DigestAt b q entries s

theorem Hashed.advance (a : Active r x) (h : Hashed base b q entries x.cpu) (tick : Nat) :
    ∃ y, Leg r tick x (record (StatusSite.hash.events base r.top 0)) y ∧
      ToEncode base b q entries y.cpu := by
  have path := StatusSite.hash.checked a.context h.located a.live r.image.branches
  obtain ⟨_,dest,same,_,_,_⟩ := StatusSite.hash.step h.located a.live r.image.branches
  obtain ⟨y,seg,active,c⟩ := a.execute tick path same.stack same.live
  rw [a.level,h.status] at seg
  rw [h.status] at dest
  refine ⟨y,Leg.wrap seg active ((same.held r.start b path.path.keeps_platform).trans (c.held r.entry)),
    h.transcript,c.pc.trans dest,?_,active.result_ptr,?_⟩
  · rw [c.regs,StatusSite.hash.jumped h.located a.live r.image.branches]
    exact h.dest
  · apply c.digest h.transcript.ready
    unfold DigestAt
    rw [same.memory]
    exact h.bytes

#print axioms DigestAt.transfer
#print axioms Hashed.advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
