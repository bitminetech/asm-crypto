import Proofs.KzgCellChallenge.X86LocalRights
import Proofs.HMACSHA256.X86FrameTrace

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (RangeReady HmacRoutine saveCode savedBase routineAddress frame_prologue_ready enteredFrame)
open Crypto.X86_64.Linked (LinkedReplay)

theorem ready_of_hmac_range {r : Crypto.HMACSHA256.Routine} {base : Val} {authority : Authority}
    {offset : Nat} {s : Cpu} {ops : List Instr} (ready : RangeReady r base authority offset s ops) :
    Ready authority s ops := by
  induction ops generalizing offset s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨_, _, _, _, _, _, live, _, rights, rest⟩ := ready
    obtain ⟨accesses, access, permission⟩ := rights
    refine ⟨live, ⟨accesses, ?_, permission⟩, ih rest⟩
    rcases i with ⟨op, len⟩
    cases op <;> try exact access
    case imulr => contradiction

private theorem saved_region (s : Cpu) : (regionSlice (frame s) 520 48).base = savedBase s := by
  change s.regs.get .rsp - 568#64 + 520#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem prologue_ready {image : Image} {base : Val} (c : Invocation image base) :
    Ready c.authority c.cpu (saveCode .key) := by
  let label := HmacRoutine.key.image
  let synthetic := base - BitVec.ofInt 64 label.offset
  have address : routineAddress synthetic label = base := by
    unfold routineAddress synthetic
    rw [BitVec.sub_add_cancel]
  have covered : label.image.size ≤ Crypto.Keccak256.byteLength (chunks image) := by
    rw [code_length]
    decide +kernel
  refine ready_of_hmac_range (frame_prologue_ready .key synthetic c.authority c.cpu
    (c.pc.trans address.symm) c.live c.direction ?_ ?_)
  · intro i hi
    rw [address]
    exact c.wrapper_authority.code i (lt_of_lt_of_le hi covered)
  · intro j hj
    have member : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
      by simp [exclusive]
    have valid := c.geometry.valid _ (List.mem_append_right _ member)
    let part := regionSlice (frame c.cpu) 520 48
    rw [← saved_region c.cpu]
    have h : part.Contains (part.base + BitVec.ofNat 64 j) :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by change _ ≤ 568; decide)) _ hj
    have inside := regionSlice_inside _ _ _ valid (by change _ ≤ 568; decide) _ h
    exact ⟨c.canonicalData _ (.inr ⟨_, member, inside⟩), c.writable _ ⟨_, member, inside⟩⟩

set_option maxHeartbeats 3000000 in
theorem exact_entry (image : Image) : checkSequence image 0 (saveCode .key) = true ∧
    checkSequence image 14 arguments = true ∧ checkSequence image 31 countCode = true ∧
    checkSequence image 47 countStores = true ∧ checkSequence image 69 (domainCode.take 8) = true ∧
    checkSequence image 123 (domainCode.drop 8) = true ∧
    checkSequence image 145 seedCode = true := by
  cases image <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem frame_path {image : Image} {base : Val} (c : Invocation image base) :
    ∃ events, LinkedReplay (family image base) c.authority c.cpu events (enteredFrame .key c.cpu) ∧
      events = eventsFor (saveCode .key) c.cpu := by
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using c.pc
  obtain ⟨events, ran, _, shape⟩ := replay_sequence (exact_entry image).1 pc c.wrapper_authority c.loaded
    (prologue_ready c)
  exact ⟨events, frame_entry image c.cpu c.live ▸ ran, shape⟩

end Crypto.Kzg.CellChallenge.X86_64
