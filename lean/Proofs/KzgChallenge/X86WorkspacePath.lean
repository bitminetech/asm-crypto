import Proofs.KzgChallenge.X86Workspace
import Proofs.KzgChallenge.X86Ready
import Proofs.KzgChallenge.X86CopyTrace

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (copySteps copyEvents)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)

private theorem work_member (s : Cpu) : workRegion s ∈ exclusiveRegions s := by simp [exclusiveRegions]

theorem blob_separated {image : Image} {base : Val} (c : Invocation image base) :
    ∀ i < CopySite.blob.count,
      CopySite.blob.count ≤ ((blobStart c.cpu).regs.get .rsi + BitVec.ofNat 64 i -
        (blobStart c.cpu).regs.get .rdi).toNat := by
  intro i inside
  rw [(blob_cursor c.cpu).1, (blob_cursor c.cpu).2.1]
  let p := c.cpu.regs.get .rsi + BitVec.ofNat 64 i
  have bm : blobRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have w := c.valid _ (List.mem_append_right _ (work_member c.cpu))
  have v := c.valid _ (List.mem_append_left _ bm)
  have hit : (blobRegion c.cpu).Contains p := caller_region_contains_offset _ v i inside
  have bv := regionSlice_valid (workRegion c.cpu) 56 131072 w (by change _ ≤ 131232; decide)
  have out : ¬(blobWindow c.cpu).Contains p := fun present =>
    c.borrow _ (work_member c.cpu) _ bm p
      ⟨regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) _ present, hit⟩
  exact caller_outside_delta _ bv p out

theorem commitment_separated {image : Image} {base : Val} (c : Invocation image base)
    {blobbed : Cpu} (done : CopyResult .blob (blobStart c.cpu) blobbed) :
    ∀ i < CopySite.commitment.count,
      CopySite.commitment.count ≤ ((readyCommitment blobbed).regs.get .rsi + BitVec.ofNat 64 i -
        (readyCommitment blobbed).regs.get .rdi).toNat := by
  intro i inside
  have cursors := commitment_cursor done
  rw [cursors.1, cursors.2.1]
  let p := c.cpu.regs.get .rdx + BitVec.ofNat 64 i
  have cm : commitmentRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have w := c.valid _ (List.mem_append_right _ (work_member c.cpu))
  have v := c.valid _ (List.mem_append_left _ cm)
  have hit : (commitmentRegion c.cpu).Contains p := caller_region_contains_offset _ v i inside
  have cv := regionSlice_valid (workRegion c.cpu) 131128 48 w (by change _ ≤ 131232; decide)
  have out : ¬(commitmentWindow c.cpu).Contains p := fun present =>
    c.borrow _ (work_member c.cpu) _ cm p
      ⟨regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) _ present, hit⟩
  exact caller_outside_delta _ cv p out

private theorem readable_copy {image : Image} {base : Val} (c : Invocation image base)
    {r : Region} (member : r ∈ sharedRegions image base c.cpu) (i : Nat) (inside : i < r.bytes) :
    canonical (r.base + BitVec.ofNat 64 i) = true ∧ c.authority.readable (r.base + BitVec.ofNat 64 i) := by
  have valid := c.valid r (List.mem_append_left _ member)
  have here : (scope image base c.cpu).protected (r.base + BitVec.ofNat 64 i) :=
    .inl ⟨_, member, caller_region_contains_offset r valid i inside⟩
  exact ⟨c.canonicalData _ here, c.readable _ here⟩

private theorem writable_copy {image : Image} {base : Val} (c : Invocation image base)
    (off n i : Nat) (fits : off + n ≤ 131232) (inside : i < n) :
    let addr := (workRegion c.cpu).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    canonical addr = true ∧ c.authority.writable addr := by
  have member := work_member c.cpu
  have valid := c.valid _ (List.mem_append_right _ member)
  dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have owns : (scope image base c.cpu).exclusive ((workRegion c.cpu).base + BitVec.ofNat 64 (off + i)) :=
    ⟨_, member, caller_region_contains_offset _ valid _ (by change off + i < 131232; omega)⟩
  exact ⟨c.canonicalData _ (.inr owns), c.writable _ owns⟩

set_option maxHeartbeats 2000000 in
theorem fetched_blob {image : Image} {base : Val} (c : Invocation image base)
    (code : loaded (chunks image) base (blobStart c.cpu)) :
    let s := blobStart c.cpu
    let out := copySteps s (CopySite.blob.count + 1)
    LinkedReplay (family image base) c.authority s
      (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) CopySite.blob.count) out ∧ CopyResult .blob s out := by
  dsimp only
  have regs := blob_cursor c.cpu
  have pc : (blobStart c.cpu).rip = base + BitVec.ofNat 64 CopySite.blob.offset := by rw [regs.2.2.2, c.pc]; rfl
  have live : (blobStart c.cpu).ms = none := (Crypto.HMACSHA256.X86_64.entered_frame_live .key c.cpu).trans c.live
  have df : (blobStart c.cpu).flags.df = false := by
    change (Crypto.HMACSHA256.X86_64.enteredFrame .key c.cpu).flags.df = false
    exact (Crypto.HMACSHA256.X86_64.entered_frame_direction .key c.cpu).trans c.direction
  have count : (blobStart c.cpu).regs.get .rcx = BitVec.ofNat 64 CopySite.blob.count := rfl
  have apart := blob_separated c
  refine ⟨copy_fetched _ .blob pc c.wrapper_authority code
    (code_byte c pc (len := 2) (by cases image <;> decide +kernel)) live df count apart ?_ ?_,
    copy_result .blob _ live df count apart⟩
  · intro i inside
    rw [regs.1]
    exact readable_copy c (r := blobRegion c.cpu) (by simp [sharedRegions]) i inside
  · intro i inside
    rw [regs.2.1]
    exact writable_copy c 56 131072 i (by decide) inside

set_option maxHeartbeats 2000000 in
theorem fetched_commitment {image : Image} {base : Val} (c : Invocation image base) {blobbed : Cpu}
    (done : CopyResult .blob (blobStart c.cpu) blobbed)
    (code : loaded (chunks image) base (readyCommitment blobbed)) :
    let s := readyCommitment blobbed
    let out := copySteps s (CopySite.commitment.count + 1)
    LinkedReplay (family image base) c.authority s
      (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) CopySite.commitment.count) out ∧
      CopyResult .commitment s out := by
  dsimp only
  have regs := commitment_cursor done
  have pc : (readyCommitment blobbed).rip = base + BitVec.ofNat 64 CopySite.commitment.offset := by
    change blobbed.rip + 8#64 = _
    rw [done.next, (blob_cursor c.cpu).2.2.2, c.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have live : (readyCommitment blobbed).ms = none := done.live
  have df : (readyCommitment blobbed).flags.df = false := by
    change blobbed.flags.df = false
    rw [done.flags]
    change (Crypto.HMACSHA256.X86_64.enteredFrame .key c.cpu).flags.df = false
    exact (Crypto.HMACSHA256.X86_64.entered_frame_direction .key c.cpu).trans c.direction
  have count : (readyCommitment blobbed).regs.get .rcx = BitVec.ofNat 64 CopySite.commitment.count := rfl
  have apart := commitment_separated c done
  refine ⟨copy_fetched _ .commitment pc c.wrapper_authority code
    (code_byte c pc (len := 2) (by cases image <;> decide +kernel)) live df count apart ?_ ?_,
    copy_result .commitment _ live df count apart⟩
  · intro i inside
    rw [regs.1]
    exact readable_copy c (r := commitmentRegion c.cpu) (by simp [sharedRegions]) i inside
  · intro i inside
    rw [regs.2.1]
    exact writable_copy c 131128 48 i (by decide) inside

end Crypto.Kzg.Challenge.X86_64
