import Proofs.BlsFp2Inverse.X86MulOperands
import Proofs.BlsFpAdd.X86StandardEntryPath
import Proofs.BlsFpAdd.X86StandardSerial

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.BlsFpNeg.X86_64 (memoryWords)

set_option maxRecDepth 10000

theorem nested_return_base {base : Val} {c : Invocation fast base} {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) :
    (nestedReturn c.cpu).base = s.regs.get .rsp := by
  unfold nestedReturn frame
  rw [stackRegion_slice _ _ _ _ (by decide), sp]
  rfl

theorem nested_return_valid {base : Val} (c : Invocation fast base) : (nestedReturn c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide)

theorem nested_return_inside {base : Val} (c : Invocation fast base) (p : Val) :
    (nestedReturn c.cpu).Contains p → (nestedFrame c.cpu).Contains p := by
  have eq : nestedReturn c.cpu = regionSlice (nestedFrame c.cpu) 1000 8 := by
    change (⟨(frame c.cpu).base + 1000#64, 8⟩ : Region) =
      ⟨(frame c.cpu).base + 0#64 + 1000#64, 8⟩
    rw [BitVec.add_zero]
  rw [eq]
  exact regionSlice_inside _ _ _ (nestedFrame_valid c) (by change 1000 + 8 ≤ 1008; decide) p

theorem slot_contains_byte {base : Val} (c : Invocation fast base) (slot : Slot) (tracked : slot.tracked)
    (j : Nat) (fits : j < 48) :
    (slot.area (layout c.cpu)).Contains ((slot.area (layout c.cpu)).base + BitVec.ofNat 64 j) :=
  caller_region_contains_offset _ (slot_valid (valid_layout c) slot tracked) j (by rwa [slot_bytes])

theorem add_grants {base : Val} {c : Invocation fast base} {before entry : Cpu}
    (regs : ChildRegisters fast .norm base c.cpu before entry) :
    Crypto.BlsFpAdd.X86_64.Standard.EntryGrants (codeBase fast base .add) c.authority entry := by
  have src : entry.regs.get .rdi = ((Slot.temporary 0).area (layout c.cpu)).base ∧
      entry.regs.get .rsi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : entry.regs.get .rdx = ((Slot.output 0).area (layout c.cpu)).base := regs.dest
  refine ⟨(c.codeRights .add).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j fits
    change canonical (entry.regs.get .rdi + BitVec.ofNat 64 j) = true ∧ _
    simp only [src.1]
    exact read_slot c (.temporary 0) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    simp only [src.2]
    exact read_slot c (.temporary 48) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    exact c.readAddPool.read _ (caller_region_contains_offset _ c.readAddPool.extent _ fits)
  · intro j fits
    simp only [dst]
    exact write_destination c .norm _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    simp only [dst]
    exact read_slot c (.output 0) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    simp only [← nested_return_base regs.nested]
    exact c.readStack _ (nestedFrame_inside c _ (nested_return_inside c _
      (caller_region_contains_offset _ (nested_return_valid c) _ fits)))

end Crypto.BlsFp2Inverse.X86_64
