import Proofs.KzgCellChallenge.X86Frame
import Proofs.HMACSHA256.X86FrameMemory

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (HmacRoutine frame_epilogue_ready routineAddress returnCode restoredState
  restored_stack_and_link restored_register restored_live frame_saved_word savedBase savedOffset)
open Crypto.Keccak256 (byteLength)

def savedRegion (s : Cpu) : Region := ⟨savedBase s, 48⟩

theorem saved_slice (s : Cpu) : savedRegion s = regionSlice (frame s) 520 48 := by
  have p : savedBase s = (frame s).base + BitVec.ofNat 64 520 := by
    change s.regs.get .rsp - 48#64 = s.regs.get .rsp - 568#64 + BitVec.ofNat 64 520
    bv_omega
  exact congrArg (fun a : Val => (⟨a, 48⟩ : Region)) p

private theorem saved_rights {image : Image} {base : Val} (c : Invocation image base)
    (j : Nat) (inside : j < 56) :
    canonical (savedBase c.cpu + BitVec.ofNat 64 j) = true ∧
      c.authority.readable (savedBase c.cpu + BitVec.ofNat 64 j) := by
  let p := savedBase c.cpu + BitVec.ofNat 64 j
  have frameMember : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive]
  have sharedMember : returnSlot c.cpu ∈ shared c.request (codeRegions image base c.cpu) := by simp [shared, codeRegions]
  have validFrame := c.geometry.valid _ (List.mem_append_right _ frameMember)
  have ret := c.geometry.valid _ (List.mem_append_left _ sharedMember)
  have property : c.scope.protected p := by
    by_cases inSaves : j < 48
    ·
      have valid := regionSlice_valid (frame c.cpu) 520 48 validFrame (by change _ ≤ 568; decide)
      have cell : (savedRegion c.cpu).Contains p := by
        have savedValid : (savedRegion c.cpu).Valid := saved_slice c.cpu ▸ valid
        exact caller_region_contains_offset _ savedValid _ inSaves
      exact .inr ⟨_, frameMember, regionSlice_inside _ _ _ validFrame
        (by change _ ≤ 568; decide) p (saved_slice c.cpu ▸ cell)⟩
    · have addr : p = (returnSlot c.cpu).base + BitVec.ofNat 64 (j - 48) := by
        change c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j =
          c.cpu.regs.get .rsp + BitVec.ofNat 64 (j - 48)
        have h : j = 48 + (j - 48) := by omega
        conv_lhs => rw [h, BitVec.ofNat_add, ← BitVec.add_assoc]
        rw [show BitVec.ofNat 64 48 = 48#64 from rfl, BitVec.sub_add_cancel]
      rw [addr]
      exact .inl ⟨_, sharedMember, caller_region_contains_offset _ ret _ (by change _ < 8; omega)⟩
  exact ⟨c.canonicalData _ property, c.readable _ property⟩

private theorem return_ready {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (pc : s.rip = base + 284#64) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64)
    (live : s.ms = none) (df : s.flags.df = false) :
    Ready c.authority s (returnCode 8#64 4) := by
  let label := HmacRoutine.key.image
  let p := base + 216#64
  let modelBase := p - BitVec.ofInt 64 label.offset
  have address : routineAddress modelBase label = p := by unfold routineAddress modelBase; rw [BitVec.sub_add_cancel]
  have region : ∀ j < label.image.size, 216 + j < byteLength (chunks image) := by
    have h : 216 + label.image.size ≤ byteLength (chunks image) := by cases image <;> decide +kernel
    exact fun j hj => by omega
  have returnPC : s.rip = routineAddress modelBase label + 68#64 := by
    rw [address, pc]
    change base + 284#64 = base + 216#64 + 68#64
    rw [BitVec.add_assoc]
    rfl
  refine ready_of_hmac_range (frame_epilogue_ready .key modelBase c.authority s returnPC live df ?_ ?_)
  · intro i hi
    change canonical (routineAddress modelBase label + BitVec.ofNat 64 i) = true ∧ _
    rw [address]
    change canonical (base + 216#64 + BitVec.ofNat 64 i) = true ∧ _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 216 = 216#64 from rfl, ← BitVec.ofNat_add]
    exact c.wrapper_authority.code (216 + i) (region i hi)
  · intro j hj
    have rel : s.regs.get .rsp + 8#64 = savedBase c.cpu := by rw [stack]; change _ = c.cpu.regs.get .rsp - 48#64; bv_omega
    change canonical (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧ c.authority.readable (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j)
    rw [rel]
    exact saved_rights c j hj

set_option maxHeartbeats 2000000 in
theorem exact_return (image : Image) : checkSequence image 284 (returnCode 8#64 4) = true := by
  cases image <;> decide +kernel

theorem return_path {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (pc : s.rip = base + 284#64) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64)
    (live : s.ms = none) (df : s.flags.df = false) (code : loaded (chunks image) base s) :
    ∃ events, LinkedReplay (family image base) c.authority s events (run (returnCode 8#64 4) s) ∧
      events.length = (returnCode 8#64 4).length ∧ events = eventsFor (returnCode 8#64 4) s := by
  obtain ⟨events, ran, count, shape⟩ := replay_sequence (exact_return image) pc c.wrapper_authority code
    (return_ready c s pc stack live df)
  exact ⟨events, ran, count, shape⟩

end Crypto.Kzg.CellChallenge.X86_64
