import Proofs.KzgComputeChallenge.X86HashSpace
import Proofs.KzgComputeBlobKzgProof.X86Semantic
import Proofs.KzgComputeBlobKzgProof.X86HashLaunch

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)
open Crypto.Kzg.Challenge.X86_64 (blobRegion commitmentRegion capacityRegion resultRegion workRegion scratchData
  sharedRegions exclusiveRegions linkage)

abbrev HashImage := Crypto.Kzg.Challenge.X86_64.Image

def CoversHash (rom : Region → Prop) (image : HashImage) (base : Val) : Prop :=
  ∀ u : Cpu, ∀ r ∈ sharedRegions image (hashBase base) u,
    r = blobRegion u ∨ r = commitmentRegion u ∨ r = capacityRegion u ∨ r = linkage u ∨ rom r

namespace HashArgs

variable (args : HashArgs base s u size)
include args

theorem inside (h : Parent s size) :
    ∀ p, (Crypto.Kzg.Challenge.X86_64.ownedStack u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 568).Contains p → _
  rw [args.stack]
  exact stack_child (used := 64) h.enough (by decide)

theorem separate (h : Parent s size) :
    (Crypto.Kzg.Challenge.X86_64.ownedStack u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 568).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 64) h.enough (by decide)

theorem blob_area : blobRegion u = (buffers s size).input := by
  unfold blobRegion
  rw [args.input]
  rfl

theorem commit_area : commitmentRegion u = (buffers s size).encoded := by
  unfold commitmentRegion
  rw [args.key]
  rfl

theorem result_area : resultRegion u = (buffers s size).scalar := by
  unfold resultRegion
  rw [args.digest]
  rfl

theorem work_area : workRegion u = regionSlice (buffers s size).transcript 8 131232 := by
  unfold workRegion scratchData
  rw [args.work]
  rfl

theorem capacity_area : capacityRegion u = regionSlice (buffers s size).transcript 0 8 := by
  unfold capacityRegion
  rw [args.work]
  simp [regionSlice]

variable (h : AtCall c u)
include h

theorem work_inside : ∀ p, (workRegion u).Contains p → (buffers s size).transcript.Contains p := by
  rw [args.work_area]
  exact regionSlice_inside _ _ _ h.ready.transcript_valid (by change 8 + 131232 ≤ 131240;decide)

theorem capacity_inside : ∀ p, (capacityRegion u).Contains p → (buffers s size).transcript.Contains p := by
  rw [args.capacity_area]
  exact regionSlice_inside _ _ _ h.ready.transcript_valid (by change 0 + 8 ≤ 131240;decide)

theorem aligned (blobAlignment : (buffers s size).blob.toNat % 8 = 0)
    (commitmentAlignment : (buffers s size).z.toNat % 8 = 0) : ∀ r ∈ [blobRegion u,commitmentRegion u,resultRegion u,workRegion u], r.base.toNat % 8 = 0 := by
  rw [args.blob_area,args.commit_area,args.result_area,args.work_area]
  intro r mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact blobAlignment
  · exact commitmentAlignment
  · exact h.ready.scalar_aligned
  · simp only [Buffers.transcript,regionSlice,BitVec.add_assoc]
    exact h.ready.slice_aligned 131296 (by decide) (by decide)

theorem digest_work : (resultRegion u).Disjoint (workRegion u) := by
  rw [args.result_area]
  exact fun p hit => h.ready.scalar_transcript p ⟨hit.1,args.work_inside h p hit.2⟩

theorem stack_digest : (Crypto.Kzg.Challenge.X86_64.ownedStack u).Disjoint (resultRegion u) := by
  rw [args.result_area]
  exact fun p hit => c.mapping.stackStorage p ⟨args.inside h.parent p hit.1,h.ready.scalar_inside p hit.2⟩

theorem stack_work : (Crypto.Kzg.Challenge.X86_64.ownedStack u).Disjoint (workRegion u) :=
  fun p hit => c.mapping.stackStorage p ⟨args.inside h.parent p hit.1,
    h.ready.transcript_inside p (args.work_inside h p hit.2)⟩

theorem owned (r : Region) (member : r ∈ exclusiveRegions u) (p : Address) (hit : r.Contains p) :
    (scope rom profile base s size).exclusive p := by
  simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · rw [args.result_area] at hit
    exact .inr (.inl (h.ready.scalar_inside p hit))
  · exact .inr (.inl (h.ready.transcript_inside p (args.work_inside h p hit)))
  · exact .inl (args.inside h.parent p hit)

variable {image : HashImage} (covered : CoversHash rom image base)
include covered

theorem delegate : Delegated (scope rom profile base s size) (Crypto.Kzg.Challenge.X86_64.scope image (hashBase base) u) := by
  constructor
  · rintro p ⟨r,member,hit⟩
    rcases covered u r member with rfl | rfl | rfl | rfl | fixed
    · rw [args.blob_area] at hit
      exact .inl (.inl hit)
    · rw [args.commit_area] at hit
      exact .inl (.inr (.inr (.inl hit)))
    · exact .inr (.inr (.inl (h.ready.transcript_inside p (args.capacity_inside h p hit))))
    · exact .inr (.inl (c.local_inside p (h.incoming_inside p hit)))
    · exact .inl (.inr (.inr (.inr ⟨_,rom_listed fixed,hit⟩)))
  · rintro p ⟨r,member,hit⟩
    exact args.owned h r member p hit

theorem valid : ∀ r ∈ sharedRegions image (hashBase base) u ++ exclusiveRegions u, r.Valid := by
  intro r member
  rcases List.mem_append.mp member with shared|exclusive
  · rcases covered u r shared with rfl | rfl | rfl | rfl | fixed
    · rw [args.blob_area];exact h.ready.input
    · rw [args.commit_area];exact h.ready.encoded
    · rw [args.capacity_area]
      exact regionSlice_valid _ _ _ h.ready.transcript_valid (by change 0 + 8 ≤ 131240;decide)
    · exact h.incoming_valid
    · exact c.mapping.constantsValid _ (rom_listed fixed)
  · simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at exclusive
    rcases exclusive with rfl|rfl|rfl
    · rw [args.result_area];exact h.ready.scalar_valid
    · rw [args.work_area]
      exact regionSlice_valid _ _ _ h.ready.transcript_valid (by change 8 + 131232 ≤ 131240;decide)
    · exact stackRegion_valid (u.regs.get .rsp) 568 (Nat.le_trans (by decide) h.room)

theorem borrow : ∀ w ∈ exclusiveRegions u, ∀ r ∈ sharedRegions image (hashBase base) u, w.Disjoint r := by
  intro w owned r member p hit
  have excl := args.owned h w owned p hit.1
  rcases covered u r member with rfl | rfl | rfl | rfl | fixed
  · rw [args.blob_area] at hit
    exact c.mapping.apart p (.inl hit.2) excl
  · rw [args.commit_area] at hit
    exact c.mapping.apart p (.inr (.inr (.inl hit.2))) excl
  · have trans := args.capacity_inside h p hit.2
    simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at owned
    rcases owned with rfl|rfl|rfl
    · rw [args.result_area] at hit
      exact h.ready.scalar_transcript p ⟨hit.1,trans⟩
    · rw [args.work_area,args.capacity_area] at hit
      exact regionSlices_disjoint _ 0 8 8 131232 h.ready.transcript_valid (by decide)
        (by change 8 + 131232 ≤ 131240;decide) p ⟨hit.2,hit.1⟩
    · exact c.mapping.stackStorage p ⟨args.inside h.parent p hit.1,h.ready.transcript_inside p trans⟩
  · have localHit := h.incoming_inside p hit.2
    have stackHit := c.local_inside p localHit
    simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at owned
    rcases owned with rfl|rfl|rfl
    · rw [args.result_area] at hit
      exact c.mapping.stackStorage p ⟨stackHit,h.ready.scalar_inside p hit.1⟩
    · exact c.mapping.stackStorage p ⟨stackHit,h.ready.transcript_inside p (args.work_inside h p hit.1)⟩
    · exact args.separate h.parent p ⟨hit.1,localHit⟩
  · exact c.mapping.constantsApart _ (rom_listed fixed) p excl hit.2

#print axioms borrow
end HashArgs
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
