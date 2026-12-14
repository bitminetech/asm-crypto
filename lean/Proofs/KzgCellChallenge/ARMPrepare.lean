import Proofs.KzgCellChallenge.ARMInvocation
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode enteredState enter_code frameMem writeWords
  writeWords_canRead writeWords_canWrite writeWords_outside read64_eq_of_cells)

def framed (s : State) : State := enteredState s 96#64
def start (s : State) : State := runDecoded domain (runDecoded metadata (framed s))

private theorem alignment_mask (address : Word) (aligned : address.toNat % 16 = 0) :
    address &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (address &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

private theorem saved_access {image : Image} {base : Word} (c : Invocation image base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have rights := c.write_exclusive (r := frame c.cpu) (by simp [exclusive]) (416 + 8 * i.val) 8
    (by change 416 + 8 * i.val + 8 ≤ 512; have := i.isLt; omega)
  have savedBase : (frame c.cpu).base + 416#64 = c.cpu.sp - 96#64 := by
    change c.cpu.sp - 512#64 + 416#64 = _
    bv_omega
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 416 = 416#64 from rfl, savedBase] at rights
  exact rights

theorem frame_effect {image : Image} {base : Word} (c : Invocation image base) :
    runDecoded (saveCode 96#64) c.cpu = framed c.cpu := by
  have aligned : c.cpu.spAligned = true := by simp [Arm64.State.spAligned, alignment_mask _ c.stackAligned]
  have saved := Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAligned
    (by decide) (by have := c.stackAvailable; omega)
  exact enter_code _ _ aligned (alignment_mask _ saved) (saved_access c)

theorem framed_read {image : Image} {base : Word} (c : Invocation image base) (p : Word) (n : Nat)
    (allowed : c.cpu.mem.canRead p n = true) : (framed c.cpu).mem.canRead p n = true :=
  writeWords_canRead _ _ _ _ _ _ allowed

theorem framed_write {image : Image} {base : Word} (c : Invocation image base) (p : Word) (n : Nat)
    (allowed : c.cpu.mem.canWrite p n = true) : (framed c.cpu).mem.canWrite p n = true := by
  change (frameMem c.cpu 96#64).canWrite p n = true
  unfold frameMem
  rw [writeWords_canWrite]
  exact allowed

theorem framed_shared {image : Image} {base : Word} (c : Invocation image base) (p : Word)
    (held : c.scope.shared p) : (framed c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have sm : frame c.cpu ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [exclusive]
  obtain ⟨r, rm, hit⟩ := held
  have noStack : ¬(frame c.cpu).Contains p := fun inside => c.geometry.readWrite _ sm _ rm p ⟨inside, hit⟩
  have dv := caller_outside_delta (frame c.cpu) (c.geometry.valid _ (List.mem_append_right _ sm)) p noStack
  have offset : c.cpu.sp - 96#64 = (frame c.cpu).base + 416#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 512#64 + 416#64
    bv_omega
  change (frameMem c.cpu 96#64).cells p = _
  unfold frameMem
  apply writeWords_outside
  rw [offset, Crypto.HMACSHA256.copy_offset_distance p (frame c.cpu).base 416 (by change 512 ≤ _ at dv; omega)]
  change 512 ≤ _ at dv
  omega

private theorem request_read {image : Image} {base : Word} (c : Invocation image base)
    (off : Nat) (fits : off + 8 ≤ 56) :
    c.cpu.mem.canRead (c.cpu.readReg64 .x1 + BitVec.ofNat 64 off) 8 = true := by
  rw [c.requestAddress]
  exact c.read_shared (r := c.request.request)
    (by simp [shared, RequestLayout.shared]) off 8 fits

private theorem work_write {image : Image} {base : Word} (c : Invocation image base)
    (off : Nat) (fits : off + 8 ≤ 72) :
    c.cpu.mem.canWrite (c.cpu.readReg64 .x2 + BitVec.ofNat 64 off) 8 = true := by
  exact c.write_exclusive (r := c.args.work (c.cpu.readReg64 .x2))
    (by simp [exclusive]) off 8 (by change off + 8 ≤ (72 + _ + _) + 32; omega)

theorem metadata_ready {image : Image} {base : Word} (c : Invocation image base) :
    MetadataGrants (framed c.cpu) := by
  refine ⟨framed_read c _ _ ?_, framed_read c _ _ (request_read c 16 (by decide)),
    framed_write c _ _ ?_, framed_write c _ _ (work_write c 8 (by decide)),
    framed_write c _ _ (work_write c 16 (by decide))⟩
  · simpa using request_read c 0 (by decide)
  · simpa using work_write c 0 (by decide)

theorem metadata_shared {image : Image} {base : Word} (c : Invocation image base) (p : Word)
    (held : c.scope.shared p) :
    (runDecoded metadata (framed c.cpu)).mem.cells p = c.cpu.mem.cells p := by
  have effect := writes_metadata _ (metadata_ready c)
  have wm : c.args.work (c.cpu.readReg64 .x2) ∈ exclusive c.args
      (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by simp [exclusive]
  have workSize : ¬(c.args.work (c.cpu.readReg64 .x2)).Contains p := by
    obtain ⟨r, rm, present⟩ := held
    exact fun hit => c.geometry.readWrite _ wm _ rm p ⟨hit, present⟩
  have outside := caller_outside_delta _ (c.geometry.valid _ (List.mem_append_right _ wm)) p workSize
  rw [effect.mem]
  refine (writeWords_outside _ _ _ _ _ ?_).trans (framed_shared c p held)
  change workExtent _ _ ≤ (p - c.cpu.readReg64 .x2).toNat at outside
  change 24 ≤ (p - c.cpu.readReg64 .x2).toNat
  unfold workExtent inputExtent at outside
  omega

private theorem shared_word {image : Image} {base : Word} (c : Invocation image base)
    (offset : Nat) (fits : offset + 8 ≤ 16) :
    (runDecoded metadata (framed c.cpu)).mem.read64 ((domainRegion base).base + BitVec.ofNat 64 offset) =
      c.cpu.mem.read64 ((domainRegion base).base + BitVec.ofNat 64 offset) := by
  have pool : domainRegion base ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, codeRegions]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact metadata_shared c _ ⟨_, pool, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ pool))
    _ (by change offset + i.val < 16; have := i.isLt; omega)⟩

theorem domain_ready {image : Image} {base : Word} (c : Invocation image base) :
    DomainGrants (runDecoded metadata (framed c.cpu)) := by
  let s := runDecoded metadata (framed c.cpu)
  have effect := writes_metadata (framed c.cpu) (metadata_ready c)
  have phasePC : s.pc = base + 84#64 := by
    rw [effect.pc]
    change c.cpu.pc + 28#64 + 56#64 = _
    rw [c.pc, BitVec.add_assoc]
    rfl
  have lo : s.pc + 9196#64 = (domainRegion base).base := by
    rw [phasePC, BitVec.add_assoc]
    rfl
  have hi : s.pc + 9204#64 = (domainRegion base).base + 8#64 := by
    rw [phasePC]
    change base + 84#64 + 9204#64 = base + 9280#64 + 8#64
    bv_omega
  have pool : domainRegion base ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, codeRegions]
  have canLoad (off : Nat) (fits : off + 8 ≤ 16) :
      s.mem.canRead ((domainRegion base).base + BitVec.ofNat 64 off) 8 = true := by
    rw [effect.mem]
    exact writeWords_canRead _ _ _ _ _ _ (framed_read c _ _ (c.read_shared pool off 8 fits))
  have canStore (off : Nat) (fits : off + 8 ≤ 72) :
      s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 off) 8 = true := by
    rw [effect.mem, effect.work, writeWords_canWrite]
    exact framed_write c _ _ (work_write c off fits)
  refine ⟨?_, ?_, ?_, ?_, canStore 24 (by decide), canStore 32 (by decide),
    canStore 40 (by decide), canStore 48 (by decide), canStore 56 (by decide), canStore 64 (by decide)⟩
  · rw [lo]; simpa using canLoad 0 (by decide)
  · rw [hi]; exact canLoad 8 (by decide)
  · rw [lo]
    have first := shared_word c 0 (by decide)
    simpa using first.trans (by simpa using c.literalLow)
  · rw [hi]
    exact (shared_word c 8 (by decide)).trans c.literalHigh

end Crypto.Kzg.CellChallenge.ARM64
