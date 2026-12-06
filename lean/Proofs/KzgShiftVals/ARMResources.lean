import Proofs.KzgShiftVals.ARMEnter
import Proofs.KzgShiftVals.ARMSeed
import Proofs.KzgShiftVals.ARMMemory

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def savedArea (s : State) : Region := ⟨s.sp - 96#64, 96⟩

theorem saved_slice (s : State) : regionSlice (frameArea s) 32 96 = savedArea s :=
  stackRegion_slice _ _ _ _ (by decide)

theorem local_slice (s : State) : regionSlice (frameArea s) 0 32 = localPower s := by
  simp [regionSlice, localPower]

theorem saved_valid {base : Word} (c : Invocation base) : (savedArea c.cpu).Valid := by
  rw [← saved_slice]
  exact regionSlice_valid _ _ _ c.frame_valid (by change 32 + 96 ≤ 128; decide)

theorem local_valid {base : Word} (c : Invocation base) : (localPower c.cpu).Valid := by
  rw [← local_slice]
  exact regionSlice_valid _ _ _ c.frame_valid (by change 0 + 32 ≤ 128; decide)

theorem local_inside {base : Word} (c : Invocation base) (p : Word) (member : (localPower c.cpu).Contains p) :
    (frameArea c.cpu).Contains p := by
  rw [← local_slice] at member
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 32 ≤ 128; decide) p member

theorem saved_inside {base : Word} (c : Invocation base) (p : Word) (member : (savedArea c.cpu).Contains p) :
    (frameArea c.cpu).Contains p := by
  rw [← saved_slice] at member
  exact regionSlice_inside _ _ _ c.frame_valid (by change 32 + 96 ≤ 128; decide) p member

theorem locals_separate {base : Word} (c : Invocation base) :
    (localPower c.cpu).Disjoint (savedArea c.cpu) := by
  rw [← local_slice, ← saved_slice]
  exact regionSlices_disjoint _ 0 32 32 96 c.frame_valid (by decide) (by change 32 + 96 ≤ 128; decide)

theorem saved_memory {base : Word} (c : Invocation base) :
    MemoryChange c.cpu.mem (entered c.cpu).mem (savedArea c.cpu).Contains := by
  rw [(enter_fields c).memory, frameMem]
  exact write_words _ _ 12 _ (saved_valid c)

theorem enter_linked {base : Word} (c : Invocation base) :
    ∃ trace, trace.length = 11 ∧ LinkedExecution (imageAt base) c.cpu trace (entered c.cpu) := by
  have fields := enter_fields c
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using c.pc
  obtain ⟨trace, replay, path⟩ := wrapper_fragment fragments_checked.1 pc (c.loaded .shift) (fields.live.trans c.live)
  exact ⟨trace, replay.event_count.trans (by decide +kernel), path⟩

private theorem one_member (base : Word) : literalArea base ∈ fixedRegions base := by
  simp [fixedRegions]

theorem seed_grants {base : Word} (c : Invocation base) : SeedGrants (entered c.cpu) (literalArea base).base := by
  have fields := enter_fields c
  have memory := saved_memory c
  have valid := c.fixedValid (literalArea base) (one_member base)
  refine ⟨?_, ?_⟩
  · intro i
    exact memory.readings _ _ (caller_region_read _ _ valid (c.fixedReadable _ (one_member base)) (8 * i.val)
      8 (by change 8 * i.val + 8 ≤ 32; omega))
  · intro i
    rw [memory.writings, fields.stack]
    exact caller_region_write c.cpu.mem (localPower c.cpu) (local_valid c)
      (fun p h => c.stackWritable p (local_inside c p h)) (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 32; omega)

theorem seed_model {base : Word} (c : Invocation base) :
    Seeded (entered c.cpu) (seeded (entered c.cpu)) (literalArea base).base := by
  have fields := enter_fields c
  have address : (entered c.cpu).pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x2c) + 40#64 = (literalArea base).base := by
    rw [fields.pc, c.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have stack : (⟨(entered c.cpu).sp, 32⟩ : Region) = localPower c.cpu := by
    rw [fields.stack]
    rfl
  have source : (⟨(literalArea base).base, 32⟩ : Region) = literalArea base := rfl
  apply seed_fields _ _ (seed_grants c) address
  · exact source.symm ▸ c.fixedValid _ (one_member base)
  · exact stack.symm ▸ local_valid c
  · rw [stack, source]
    exact fun p h => c.stackFixed _ (one_member base) p ⟨local_inside c p h.1, h.2⟩

theorem seed_value {base : Word} (c : Invocation base) :
    readLimbs (entered c.cpu).mem (literalArea base).base = Crypto.Kzg.FrInverse.oneWords := by
  have keep := saved_memory c
  have source := keep.read_scalar (c.fixedValid _ (one_member base)) (by change 32 ≤ 32; decide)
    (fun p h member => c.stackFixed _ (one_member base) p ⟨saved_inside c p member, h⟩)
  exact source.trans c.literalOne

theorem seed_linked {base : Word} (c : Invocation base) :
    ∃ trace, trace.length = 19 ∧ LinkedExecution (imageAt base) c.cpu trace (seeded (entered c.cpu)) := by
  obtain ⟨head, headSize, before⟩ := enter_linked c
  have fields := enter_fields c
  have seed := seed_model c
  have pc : (entered c.cpu).pc = base + BitVec.ofNat 64 44 := by rw [fields.pc, c.pc]
  have active := seed.live.trans (fields.live.trans c.live)
  obtain ⟨tail, replay, path⟩ := wrapper_fragment fragments_checked.2.1 pc (before.keeps_code (c.loaded .shift)) active
  exact ⟨head ++ tail, by rw [List.length_append, headSize, replay.event_count]; decide +kernel, before.append path⟩

end Crypto.Kzg.ShiftVals.ARM64
