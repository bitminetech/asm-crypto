import Proofs.P256PointLoad.X86Invocation
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted pushData)
open Crypto.HMACSHA256.X86_64 (saveSlots enteredFrame savedBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

def savedAt (s : Cpu) : Region := ⟨savedBase s, 48⟩

structure Engine {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.address base) s
  input : s.regs.get .rbp = (inputAt c.cpu).base
  output : s.regs.get .rbx = (outputAt c.cpu).base
  pool : s.regs.get .r15 = (tableAt base).base
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 184#64
  running : s.ms = none
  saved : ∀ p, (savedAt c.cpu).Contains p → s.mem.read p = (enteredFrame .finish c.cpu).mem.read p

private theorem saved_slice (s : Cpu) : savedAt s = regionSlice (stackAt s) 192 48 := by
  have address : savedBase s = (stackAt s).base + 192#64 := by
    change s.regs.get .rsp - 48#64 = s.regs.get .rsp - 240#64 + 192#64
    bv_omega
  exact congrArg (fun p => Region.mk p 48) address

theorem saved_valid {base : Val} (c : Invocation base) : (savedAt c.cpu).Valid := by
  rw [saved_slice]
  exact regionSlice_valid _ _ _ c.writeStack.valid (by change 192 + 48 ≤ 240; decide)

theorem tag_away {base : Val} (c : Invocation base) :
    48 ≤ (c.cpu.regs.get .rdi - savedBase c.cpu).toNat := by
  change 48 ≤ ((inputAt c.cpu).base - (savedAt c.cpu).base).toNat
  apply caller_outside_delta _ (saved_valid c)
  intro hit
  have onStack : (stackAt c.cpu).Contains (inputAt c.cpu).base := by
    rw [saved_slice] at hit
    exact regionSlice_inside _ _ _ c.writeStack.valid (by change 192 + 48 ≤ 240; decide) _ hit
  apply c.separated _ (.inr onStack)
  exact .inr (.inr (.inl (by simpa using caller_region_contains_offset (inputAt c.cpu) c.readInput.valid 0 (by change 0 < 65; decide))))

theorem permits_write {region : Region} {a : Authority} (span : Writable a region) (offset extent : Nat)
    (fits : offset + extent ≤ region.bytes) : DataPermitted a ⟨true, region.base + BitVec.ofNat 64 offset, extent⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  change j < extent at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span.grant _ (caller_region_contains_offset _ span.valid _ (by omega))

theorem permits_read {region : Region} {a : Authority} (span : Readable a region) (offset extent : Nat)
    (fits : offset + extent ≤ region.bytes) : DataPermitted a ⟨false, region.base + BitVec.ofNat 64 offset, extent⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  change j < extent at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span.grant _ (caller_region_contains_offset _ span.valid _ (by omega))

private theorem tag_access {base : Val} (c : Invocation base) :
    DataPermitted c.authority ⟨false, c.cpu.regs.get .rdi, 1⟩ := by
  simpa [inputAt] using permits_read c.readInput 0 1 (by change 1 ≤ 65; decide)

private theorem save_accesses {base : Val} (c : Invocation base) :
    ∀ access ∈ pushData saveSlots (c.cpu.regs.get .rsp), DataPermitted c.authority access := by
  let positions : List Nat := [232, 224, 216, 208, 200, 192]
  have actual : pushData saveSlots (c.cpu.regs.get .rsp) =
      positions.map (fun offset => ⟨true, (stackAt c.cpu).base + BitVec.ofNat 64 offset, 8⟩) := by
    simp [positions, pushData, saveSlots, Crypto.Poly1305.X86_64.writeWord, stackAt,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]
  rw [actual]
  rintro event within
  obtain ⟨offset, member, rfl⟩ := List.mem_map.mp within
  have bounded : ∀ k ∈ positions, k + 8 ≤ 240 := by decide +kernel
  exact permits_write c.writeStack offset 8 (bounded offset member)

def startTrace (s : Cpu) : List Crypto.X86_64.Event := parentTrace (enter ++ setup ++ testTag) s

theorem started_observed {base : Val} (c : Invocation base) :
    LinkedReplay (family base) c.authority c.cpu (startTrace c.cpu) (tagDispatch c.cpu) ∧ Engine c (tagDispatch c.cpu) ∧
      (tagDispatch c.cpu).rip = base + (if c.cpu.mem.read (inputAt c.cpu).base = 4#8 then 45#64 else 494#64) := by
  have atReject : canonical (c.cpu.rip + 494#64) = true := by
    rw [c.entry]
    exact ((c.executable .parent).code 494 (by decide +kernel)).1
  have executable : Crypto.Poly1305.X86_64.CodeAuthority frameImage base c.authority :=
    ⟨(c.executable .parent).code, (c.executable .parent).separate⟩
  obtain ⟨events, replay⟩ := prologue_replay c.entry c.live (c.code .parent) executable (tag_away c)
    atReject (save_accesses c) (tag_access c)
  have path : LinkedReplay (family base) c.authority c.cpu (startTrace c.cpu) (tagDispatch c.cpu) := by
    unfold startTrace
    rw [← parent_trace replay]
    exact parent_linked replay
  have effect := tag_dispatch_effect c.cpu c.live (tag_away c) atReject
  refine ⟨path, ⟨fun r => path.keeps_code (c.executable r) (c.code r), effect.key, effect.output,
    ?_, effect.stack, effect.live, ?_⟩, ?_⟩
  · rw [effect.constants, c.entry]
    rfl
  · intro p _
    rw [effect.memory]
  · rw [effect.pc, c.entry]
    rfl

theorem started {base : Val} (c : Invocation base) :
    ∃ events, LinkedReplay (family base) c.authority c.cpu events (tagDispatch c.cpu) ∧ Engine c (tagDispatch c.cpu) ∧
      (tagDispatch c.cpu).rip = base + (if c.cpu.mem.read (inputAt c.cpu).base = 4#8 then 45#64 else 494#64) :=
  ⟨_, started_observed c⟩

end Crypto.P256.PointLoad.X86_64
