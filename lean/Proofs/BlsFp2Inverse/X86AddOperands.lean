import Proofs.BlsFp2Inverse.X86MulOperands
import Proofs.BlsFpAdd.X86Path
import Proofs.BlsFpAdd.X86Serial

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.BlsFpNeg.X86_64 (memoryWords)

set_option maxRecDepth 10000

theorem add_pool (base : Val) :
    codeBase base .add + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset = (pool base).base := by
  rw [pool_base]
  change base + BitVec.ofInt 64 x86AddDelta + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset =
    base + BitVec.ofInt 64 x86MulDelta + BitVec.ofNat 64 Crypto.BlsFpMul.x86ModulusOffset
  simp only [BitVec.add_assoc]
  congr 1

theorem nested_return_base {base : Val} {c : Invocation base} {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) :
    (nestedReturn c.cpu).base = s.regs.get .rsp := by
  unfold nestedReturn frame
  rw [stackRegion_slice _ _ _ _ (by decide), sp]
  rfl

theorem nested_return_valid {base : Val} (c : Invocation base) : (nestedReturn c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide)

theorem nested_return_inside {base : Val} (c : Invocation base) (p : Val) :
    (nestedReturn c.cpu).Contains p → (nestedFrame c.cpu).Contains p := by
  have eq : nestedReturn c.cpu = regionSlice (nestedFrame c.cpu) 1000 8 := by
    change (⟨(frame c.cpu).base + 1000#64, 8⟩ : Region) =
      ⟨(frame c.cpu).base + 0#64 + 1000#64, 8⟩
    rw [BitVec.add_zero]
  rw [eq]
  exact regionSlice_inside _ _ _ (nestedFrame_valid c) (by change 1000 + 8 ≤ 1008; decide) p

theorem slot_contains_byte {base : Val} (c : Invocation base) (slot : Slot) (tracked : slot.tracked)
    (j : Nat) (fits : j < 48) :
    (slot.area (layout c.cpu)).Contains ((slot.area (layout c.cpu)).base + BitVec.ofNat 64 j) :=
  caller_region_contains_offset _ (slot_valid (valid_layout c) slot tracked) j (by rwa [slot_bytes])

theorem add_grants {base : Val} {c : Invocation base} {before entry : Cpu}
    (regs : ChildRegisters .norm base c.cpu before entry) :
    Crypto.BlsFpAdd.X86_64.Grants (codeBase base .add) c.authority 0 entry := by
  have src : entry.regs.get .rsi = ((Slot.temporary 0).area (layout c.cpu)).base ∧
      entry.regs.get .rdx = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : entry.regs.get .rdi = ((Slot.output 0).area (layout c.cpu)).base := regs.dest
  refine ⟨(c.codeRights .add).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ j fits
    change canonical (entry.regs.get .rsi + BitVec.ofNat 64 j) = true ∧ _
    simp only [Crypto.BlsFpAdd.X86_64.inputAddr, src.1]
    exact read_slot c (.temporary 0) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro _ j fits
    simp only [Crypto.BlsFpAdd.X86_64.rightAddr, src.2]
    exact read_slot c (.temporary 48) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    rw [add_pool]
    exact c.readPool.read _ (caller_region_contains_offset _ c.readPool.extent _ (by change j < 56; omega))
  · intro j fits
    simp only [Crypto.BlsFpAdd.X86_64.resultAddr, dst]
    exact write_destination c .norm _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    simp only [Crypto.BlsFpAdd.X86_64.resultAddr, dst]
    exact read_slot c (.output 0) (by decide) _ (slot_contains_byte c _ (by decide) j fits)
  · intro j fits
    simp only [Crypto.BlsFpAdd.X86_64.stackAddr, ← nested_return_base regs.nested]
    exact c.readStack _ (nestedFrame_inside c _ (nested_return_inside c _
      (caller_region_contains_offset _ (nested_return_valid c) _ fits)))

end Crypto.BlsFp2Inverse.X86_64
