import Proofs.KzgChallenge.RISCVGuardTrace
import Proofs.KzgChallenge.RISCVHeaderReady
import Proofs.KzgChallenge.RISCVWorkspace

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_write caller_region_read
  write64_cells_outside)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.RISCV64 (enterCode enteredFrame_memory)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.RISCV64 (Op Replay execute DataGrants dataGrants_append observations)
open Crypto.X25519.Add.RISCV64 (execute_append)

private theorem exact_entry (image : Image) :
    fragmentOps image .entry = moveArguments ++ metadataCode ++ domainCode ++ blobArgs := by
  cases image <;> decide +kernel

private theorem protected_domain {image : Image} {base : Addr} (c : Invocation image base)
    (p : Addr) (h : (domainRegion base).Contains p) :
    (headerState c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have dm : domainRegion base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have f : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have work := c.valid _ (List.mem_append_right _ w)
  have stack := c.valid _ (List.mem_append_right _ f)
  have wd := caller_outside_delta _ work p (fun hit => c.borrow _ w _ dm p ⟨hit, h⟩)
  have sd := caller_outside_delta _ stack p (fun hit => c.borrow _ f _ dm p ⟨hit, h⟩)
  change 131232 ≤ (p - scratchData c.cpu).toNat at wd
  change 592 ≤ (p - (ownedStack c.cpu).base).toNat at sd
  rw [header_memory, writeWords_outside _ _ _ _ _ (by omega)]
  apply Crypto.HMACSHA256.RISCV64.enteredFrame_outside
  have rel : c.cpu.reg 2#5 - (BitVec.ofNat 64 112) + BitVec.ofNat 64 0 =
      (ownedStack c.cpu).base + BitVec.ofNat 64 480 := by
    change c.cpu.reg 2#5 - 112#64 + 0#64 = c.cpu.reg 2#5 - 592#64 + 480#64
    bv_omega
  change 104 ≤ (p - (c.cpu.reg 2#5 - BitVec.ofNat 64 112 + BitVec.ofNat 64 0)).toNat
  rw [rel, copy_offset_distance _ _ _ (by omega)]
  omega

private theorem domain_contents {image : Image} {base : Addr} (c : Invocation image base) :
    (headerState c.cpu).mem.read64 (domainStart base) = domainLowWord ∧
    ((headerState c.cpu).mem.write64 ((headerState c.cpu).reg 20#5 + 24#64) domainLowWord).read64 (domainStart base + 8#64) = domainHighWord := by
  have dm : domainRegion base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_left _ dm)
  have work := c.valid _ (List.mem_append_right _ w)
  have inside (i : Nat) (within : i < 16) :
      (domainRegion base).Contains (domainStart base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ valid i within
  refine ⟨?_, ?_⟩
  · refine (read64_eq_of_cells _ (fun i => protected_domain c _ (inside i.val (by have := i.isLt; omega)))).trans c.domainLow
  · refine (read64_eq_of_cells _ ?_).trans c.domainHigh
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = (8#64) from rfl, ← BitVec.ofNat_add]
    have inPool := inside (8 + j.val) (by have := j.isLt; omega)
    have out := caller_outside_delta _ work _ (fun hit => c.borrow _ w _ dm _ ⟨hit, inPool⟩)
    change 131232 ≤ (domainStart base + BitVec.ofNat 64 (8 + j.val) - scratchData c.cpu).toNat at out
    rw [(saved_arguments c.cpu).2.2.2, write64_cells_outside]
    · exact protected_domain c _ inPool
    · rw [← show BitVec.ofNat 64 24 = (24#64) from rfl, copy_offset_distance _ _ _ (by omega)]
      omega

theorem entry_effect {image : Image} {base : Addr} (c : Invocation image base) :
    execute (fragmentOps image .entry) (Qualified.passed (framed c.cpu)) = blobStart base c.cpu := by
  rw [exact_entry]
  simp only [execute_append, move_argument_effect, metadata_effect]
  change execute blobArgs (execute domainCode (headerState c.cpu)) = _
  have pc : (headerState c.cpu).pc = base + 84#64 := by rw [metadata_pc, c.pc]
  obtain ⟨lo, hi⟩ := domain_contents c
  rw [domain_effect base _ pc lo hi, blob_argument_effect]
  rfl

set_option maxHeartbeats 4500000 in
theorem entry_ready {image : Image} {base : Addr} (c : Invocation image base) :
    DataGrants (fragmentOps image .entry) (Qualified.passed (framed c.cpu)) := by
  have workMember : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have domainMember : domainRegion base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have workValid := c.valid _ (List.mem_append_right _ workMember)
  have domainValid := c.valid _ (List.mem_append_left _ domainMember)
  have workAligned := c.aligned (workRegion c.cpu) (by simp)
  have write : c.cpu.mem.canWrite (scratchData c.cpu) 56 = true := by
    have h := caller_region_write c.cpu.mem _ workValid
      (fun p hit => c.writable p ⟨_, workMember, hit⟩) 0 56 (by change _ ≤ 131232; decide)
    simpa using h
  have read : c.cpu.mem.canRead (domainStart base) 16 = true := by
    have h := caller_region_read c.cpu.mem _ domainValid
      (fun p hit => c.readable p (.inl ⟨_, domainMember, hit⟩)) 0 16 (by change _ ≤ 16; decide)
    simpa using h
  have poolAligned : (domainStart base).toNat % 8 = 0 := by
    change (base + 0x3560#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change ((base.toNat + 0x3560) % 2 ^ 64) % 8 = 0
    have := c.baseAligned
    omega
  have framedWrite : (framed c.cpu).mem.canWrite (scratchData c.cpu) 56 = true := by
    change (Crypto.HMACSHA256.RISCV64.enteredFrame .key c.cpu).mem.canWrite _ _ = true
    rw [enteredFrame_memory, writeWords_canWrite]
    exact write
  have framedRead : (framed c.cpu).mem.canRead (domainStart base) 16 = true := by
    change (Crypto.HMACSHA256.RISCV64.enteredFrame .key c.cpu).mem.canRead _ _ = true
    rw [enteredFrame_memory]
    exact writeWords_canRead _ _ _ _ _ _ read
  have hAlign : ((savedArgs (Qualified.passed (framed c.cpu))).reg 20#5).toNat % 8 = 0 := by
    simp (config := {decide := true}) [savedArgs, Qualified.passed, framed, Crypto.HMACSHA256.RISCV64.enteredFrame_reg]
    change (c.cpu.reg 12#5 + 8#64).toNat % 8 = 0 at workAligned
    simpa using workAligned
  have hWrite : (savedArgs (Qualified.passed (framed c.cpu))).mem.canWrite ((savedArgs (Qualified.passed (framed c.cpu))).reg 20#5) 56 = true := by
    simp (config := {decide := true}) [savedArgs, Qualified.passed, framed, Crypto.HMACSHA256.RISCV64.enteredFrame_reg]
    exact framedWrite
  have dPC : (headerState c.cpu).pc = base + 84#64 := by rw [metadata_pc, c.pc]
  have dAlign : ((headerState c.cpu).reg 20#5).toNat % 8 = 0 := (saved_arguments c.cpu).2.2.2.symm ▸ workAligned
  have dWrite : (headerState c.cpu).mem.canWrite ((headerState c.cpu).reg 20#5) 56 = true := by
    rw [(saved_arguments c.cpu).2.2.2, header_memory, writeWords_canWrite]
    exact framedWrite
  have dRead : (headerState c.cpu).mem.canRead (domainStart base) 16 = true := by
    rw [header_memory]
    exact writeWords_canRead _ _ _ _ _ _ framedRead
  rw [exact_entry]
  simp only [dataGrants_append, execute_append, move_argument_effect, metadata_effect]
  refine ⟨⟨⟨?_, metadata_grants _ hAlign hWrite⟩,
    domain_grants _ _ dPC dAlign dWrite poolAligned dRead⟩, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, rfl, trivial⟩

def entryOps (image : Image) : List Op :=
  entryPrefix image ++ fragmentOps image .entry

theorem wrapper_enters_blob {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ events, Replay image.chunks base c.cpu (entryOps image) events (blobStart base c.cpu) ∧
      events.length = 43 := by
  obtain ⟨head, prefixRun⟩ := prefix_replay c
  obtain ⟨code, rights⟩ := prefixRun.keeps_code c.wrapper c.wrapper_grants
  have pc : (Qualified.passed (framed c.cpu)).pc = base + BitVec.ofNat 64 Fragment.entry.offset := by
    change (framed c.cpu).pc + 16#64 = _
    rw [framed, Crypto.HMACSHA256.RISCV64.enteredFrame_pc, c.pc, BitVec.add_assoc]
    rfl
  obtain ⟨events, run⟩ := fetched_fragment image base .entry _ pc code rights (entry_ready c)
  rw [entry_effect c] at run
  have full := prefixRun.append run
  refine ⟨_, full, full.event_count.trans ?_⟩
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.RISCV64
