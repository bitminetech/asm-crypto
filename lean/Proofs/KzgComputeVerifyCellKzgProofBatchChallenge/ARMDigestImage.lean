import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestSend
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHashBridge
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHashAdmission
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

structure DigestImage (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.ARM64.Image) : Prop where
  align : (CallSite.hash.target base).toNat % 16 = 0
  facts : ∀ u, Unaltered fixed r.start u →
    HashEntry.ImageFacts image (CallSite.hash.target base) u
  immutable : ∀ u : State, u.readReg64 .x1 = (b.work q.m q.n).base →
    ∀ region ∈ regions image (CallSite.hash.target base) u, region = b.workHead q.m ∨ fixed region

namespace DigestArgs.Sent

theorem admitted (a : Sent r entries tick x y v) (m : DigestImage r image) :
    HashEntry b q entries (CallSite.hash.target base) y.cpu := by
  exact a.launch.digest r.entry a.pending.input m.align (r.image.link _)
    (a.launch.status.symm.trans a.incoming.live)

theorem nested_frame (a : Sent r entries tick x y v) (m : DigestImage r image) :
    Nested b q (stack r.start) fixed (Crypto.Kzg.CellChallenge.ARM64.frame y.cpu) (regions image (CallSite.hash.target base) y.cpu) := by
  have ch := a.launch.frame
  have room : 512 ≤ (y.cpu.sp).toNat := (by decide : 512 ≤ 2736).trans ch.room
  refine ⟨stackRegion_valid _ 512 room,?_,ch.inside 512 (by decide),?_⟩
  · have align := ch.align
    have endAt := frame_base_end _ 512 room
    change (y.cpu.sp - BitVec.ofNat 64 512).toNat % 8 = 0
    omega
  · have pos := a.launch.second.trans a.pending.input.scratchPtr
    exact fun region hit => Or.imp_right Or.inl (m.immutable _ pos region hit)

noncomputable def ready (a : Sent r entries tick x y v) (m : DigestImage r image)
    : Enough image (CallSite.hash.target base) := by
  have same := a.incoming.carried.image
  have h := a.admitted m
  exact h.enough (a.nested_frame m) r.entry.regions (m.facts _ same)
    (a.incoming.rights r.initial).read (a.incoming.rights r.initial).write

#print axioms nested_frame
#print axioms ready
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
