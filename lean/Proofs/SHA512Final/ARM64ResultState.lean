import Proofs.SHA512Final.ARM64Reference

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset runDecoded)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_outside)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.SHA512Block.ARM64 (finalReturning emitDigest_effect serializedWord finalArgs_effect seedFrame_enter)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot (blockFromBytes)

private theorem digest_reset_memory (s : Arm64.State) :
    (runDecoded digestReset s).mem = s.mem := rfl

private theorem state_outside {base s input} (entry : OutputEntry base s input) (off : Nat)
    (fit : off < 200) :
    let p := s.readReg64 .x0 + BitVec.ofNat 64 off
    736 ≤ (p - (s.sp - 736#64)).toNat ∧ 64 ≤ (p - s.readReg64 .x1).toNat ∧
      96 ≤ (p - (s.sp - 96#64)).toNat := by
  let p := s.readReg64 .x0 + BitVec.ofNat 64 off
  have inside : (stateRegion s).Contains p := caller_region_contains_offset _ entry.stateValid off fit
  have work := caller_outside_delta (stackRegion s) entry.stackValid p
    (fun hit => entry.stateFullStack p ⟨inside, hit⟩)
  exact ⟨work, caller_outside_delta (digestRegion s) entry.digestValid p
    (fun hit => entry.digestState p ⟨hit, inside⟩),
    caller_outside_delta (savedRegion s) entry.savedValid p (fun hit => entry.stateStack p ⟨inside, hit⟩)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem final_count {base s input} (entry : OutputEntry base s input) (tail : TailLoaded s input) :
    (finalDone s input.count).mem.read64 (s.readReg64 .x0 + 64#64) = input.count := by
  have restored := (final_native entry tail).2.memory
  rw [restored]
  refine Eq.trans ?_ entry.count
  apply @read64_eq_of_cells (finalReturning (finalOutput s input.count)).mem s.mem
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  let p := s.readReg64 .x0 + BitVec.ofNat 64 (64 + j.val)
  have fit : 64 + j.val < 200 := by have := j.isLt; omega
  have safe := state_outside entry _ fit
  exact (final_frame entry tail p ((by decide : 640 ≤ 736).trans safe.1)
    (stateHashGap _ _ (by omega) fit) (stateCountGap _ j) safe.2.1).trans
      (writeWords_outside s.mem (s.sp - 96#64) _ 12 p safe.2.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem final_buffer {base s input} (entry : OutputEntry base s input) (tail : TailLoaded s input) :
    blockFromBytes (finalDone s input.count).mem (s.readReg64 .x0 + 72#64) =
      lastPadBlock (paddingWitness input) := by
  let core := lastEntry s input
  let start := digestSite s input
  obtain ⟨site, admitted⟩ := last_block entry.toBorrowEntry tail
  have ptr : core.readReg64 .x1 = s.readReg64 .x0 + 72#64 := site.data
  refine Eq.trans ?_ (last_octets entry.toBorrowEntry tail)
  rw [ptr, final_memory entry tail]
  apply blockFromBytes_congr
  intro j fit
  apply Crypto.ARM64.Imported.read8_of_cell
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
  let p := s.readReg64 .x0 + BitVec.ofNat 64 (72 + j)
  have within : 72 + j < 200 := by omega
  have safe := state_outside entry _ within
  have loop := digest_site entry tail
  have stores := emitDigest_effect start loop.grant 8 (by decide)
  have after : (finalOutput s input.count).mem.cells p = start.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) stores.memory).trans
      (writeWords_outside start.mem (start.readReg64 .x20) (serializedWord start) 8 p
        (by rw [loop.output]; exact safe.2.1))
  have step : start.mem = (returned core 1).mem := digest_reset_memory (returned core 1)
  exact after.trans ((congrArg (fun m : Arm64.Memory => m.cells p) step).trans
    (@block_frame base s core site admitted p ((by decide : 640 ≤ 736).trans safe.1) (stateHashGap _ _ (by omega) within)))

end Crypto.SHA512Final.ARM64
