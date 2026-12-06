import Proofs.Ed25519ScalarReduce.X86ReturnRun

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.PublicKey.X86_64 (snapshotWords_frame)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_memory frame_saved_word store64_outside)
open Crypto.X86_64 (savedReg byteView_read)

theorem Invocation.save_valid {base : Val} (call : Invocation base) : (saveRegion call.cpu).Valid := by
  rw [save_slice]
  exact regionSlice_valid _ _ _ call.scratch.extent (by change 240 ≤ 240; decide)

theorem Invocation.saved_separate {base : Val} (call : Invocation base) (off len : Nat)
    (fits : off + len ≤ 192) (p : Val) (saved : (saveRegion call.cpu).Contains p) :
    ¬ (regionSlice (scratchRegion call.cpu) off len).Contains p := by
  rw [save_slice] at saved
  exact fun other => regionSlices_disjoint _ off len 192 48 call.scratch.extent fits
    (by change 240 ≤ 240; decide) p ⟨other, saved⟩

theorem Invocation.saved_outside_output {base : Val} (call : Invocation base) (p : Val)
    (saved : (saveRegion call.cpu).Contains p) : ¬ (outputRegion call.cpu).Contains p := by
  have inStack : (scratchRegion call.cpu).Contains p := by
    rw [save_slice] at saved
    exact regionSlice_inside _ _ _ call.scratch.extent (by change 240 ≤ 240; decide) p saved
  exact fun other => call.scratchOutput p ⟨inStack, other⟩

theorem Invocation.saved_call_memory {base : Val} (call : Invocation base) (site : Site) (s : Cpu)
    (sp : s.regs.get .rsp = (snapshotRegion call.cpu).base) (p : Val) (saved : (saveRegion call.cpu).Contains p) :
    (site.called base s).mem.read p = s.mem.read p := by
  let slot := regionSlice (scratchRegion call.cpu) 48 8
  have valid : slot.Valid := regionSlice_valid _ _ _ call.scratch.extent (by change 56 ≤ 240; decide)
  have link : slot.base = s.regs.get .rsp - 8#64 := by
    rw [sp]
    change call.cpu.regs.get .rsp - 240#64 + 48#64 = call.cpu.regs.get .rsp - 184#64 - 8#64
    bv_omega
  have apart := caller_outside_delta slot valid p (call.saved_separate 48 8 (by decide) p saved)
  rw [link] at apart
  rw [(site.call_state base s).2.2.1]
  exact store64_outside s.mem _ _ p apart

theorem Invocation.saved_initial {base : Val} (call : Invocation base) (i : Fin 6) :
    (lowerEntry base call.cpu).mem.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset i)) =
      call.cpu.regs.get (savedReg i) := by
  let s := call.cpu
  have capture := captured_fields base s call.live call.entry
  have capturedWord : (captured s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
    rw [capture.memory, ← frame_saved_memory .entry]
    exact frame_saved_word .entry s i
  refine Eq.trans ?_ capturedWord
  apply Mem.readN_congr
  intro j jFit
  let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
  have off : savedOffset i + j < 48 := by
    change j < 8 at jFit
    have bounded := i.isLt
    unfold savedOffset
    omega
  have pSaved : (saveRegion s).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.save_valid _ off
  have snapshots (k : Nat) (bound : k < 8) :
      8 ≤ (p - ((captured s).regs.get .rsp + BitVec.ofNat 64 (0 + 8 * k))).toNat := by
    let slot := regionSlice (scratchRegion s) (56 + 8 * k) 8
    have sizes : 56 + 8 * k + 8 ≤ 192 := by omega
    have slotValid : slot.Valid := regionSlice_valid _ _ _ call.scratch.extent (by change 56 + 8 * k + 8 ≤ 240; omega)
    have address : slot.base = (captured s).regs.get .rsp + BitVec.ofNat 64 (0 + 8 * k) := by
      rw [capture.stack]
      change s.regs.get .rsp - 240#64 + BitVec.ofNat 64 (56 + 8 * k) =
        s.regs.get .rsp - 184#64 + BitVec.ofNat 64 (0 + 8 * k)
      rw [BitVec.ofNat_add, Nat.zero_add, ← BitVec.add_assoc]
      bv_omega
    rw [← address]
    exact caller_outside_delta slot slotValid p (call.saved_separate _ _ sizes p pSaved)
  have same := snapshotWords_frame (captured s) .rdi 0 8 capture.alive p snapshots
  rw [← same_snapshot_instructions] at same
  have unchanged : (afterSnapshots s).mem.read p = (captured s).mem.read p := by
    simpa only [byteView_read] using read8_of_cell p same
  have pushed := call.saved_call_memory .lowerProduct (beforeFirst s) call.first_arguments.2.1 p pSaved
  rw [call.first_arguments.2.2.2.2.2.2.2.2.1] at pushed
  exact pushed.trans unchanged

end Crypto.Ed25519.ScalarReduce.X86_64
