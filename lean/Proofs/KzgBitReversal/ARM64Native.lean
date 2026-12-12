import Proofs.KzgBitReversal.ARM64ScanReplay

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)

private theorem guard_checked : checkStraightLine image 8 [zeroSize] = true := by decide +kernel
private theorem setup_checked : checkStraightLine image 12 setup = true := by decide +kernel
private theorem return_checked : checkStraightLine image 96 finish = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem invocation_replay {base : Word} (bits stride : Nat) (s : Arm64.State)
    (entry : s.pc = base + 8#64) (imageLoaded : (image base).CodeLoaded s.mem)
    (running : s.status = .Running) (bitsPositive : 0 < bits) (bitsFit : bits < 64)
    (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (size : s.readReg64 .x2 = BitVec.ofNat 64 stride)
    (length : s.readReg64 .x1 = BitVec.ofNat 64 (2 ^ bits))
    (allowed : arenaGrants (s.readReg64 .x0) bits stride s.mem) :
    ∃ events, Replay (image base) s (invocationCode bits stride) events
      (runDecoded (invocationCode bits stride) s) := by
  by_cases empty : stride = 0
  · subst stride
    change s.readReg64 .x2 = 0#64 at size
    rw [show invocationCode bits 0 = ([zeroSize] ++ finish) by rfl, zero_size_outcome s size]
    exact zero_size_replay s entry imageLoaded running size
  · let checked := runDecoded [zeroSize] s
    let ready := runDecoded setup checked
    let finished := runDecoded (scanCode bits stride (2 ^ bits) 0) ready
    obtain ⟨guardPC, guardMem, guardRegs, guardLive, guardSP⟩ := skip_effect s
    change checked.regs = s.regs at guardRegs
    change checked.sp = s.sp at guardSP
    have same (r : Arm64.Reg) : checked.readReg64 r = s.readReg64 r := by
      cases r <;> simp [Arm64.State.readReg64, guardRegs, guardSP]
    have initialPC : s.pc = base + 8#64 := entry
    have guardRunning := guardLive.trans running
    obtain ⟨_, guard⟩ := fragment_replay guard_checked initialPC imageLoaded guardRunning
    have checkedCode : (image base).CodeLoaded checked.mem := by rwa [guardMem]
    have nonzero : s.readReg64 .x2 ≠ 0#64 := by
      rw [size]
      intro h
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero,
        Nat.mod_eq_of_lt (stride_bound bits stride bitsPositive extent)] at h'
      exact empty h'
    have setupPC : checked.pc = base + 12#64 := by
      rw [guardPC, if_neg nonzero, entry, BitVec.add_assoc]
      rfl
    obtain ⟨shift, count, pc, mem, readyLive, _, pointer, nReg, sizeReg, _⟩ :=
      setup_effect checked bits bitsPositive bitsFit ((same .x1).trans length)
    have readyCode : (image base).CodeLoaded ready.mem := by rwa [mem]
    have readyRunning := readyLive.trans guardRunning
    obtain ⟨_, prepare⟩ := fragment_replay setup_checked setupPC checkedCode readyRunning
    have scanPC : ready.pc = base + 24#64 := by
      rw [pc, setupPC, BitVec.add_assoc]
      rfl
    have boot : ScanReady bits stride 0 ready := by
      refine ⟨count, sizeReg.trans ((same .x2).trans size), shift, nReg.trans ((same .x1).trans length), ?_⟩
      rw [pointer, same .x0, mem, guardMem]
      exact allowed
    have notEmpty : 2 ^ bits ≠ 0 := by positivity
    have scanAt : ready.pc = base + (if 2 ^ bits = 0 then 96#64 else 24#64) := by
      rw [if_neg notEmpty]
      exact scanPC
    obtain ⟨_, loop, finishedCode⟩ := scan_replay (2 ^ bits) 0 ready scanAt readyCode readyRunning
      bitsPositive bitsFit (Nat.pos_of_ne_zero empty) multiple extent (Nat.zero_add _) boot
    have result := scan_effect (2 ^ bits) 0 ready bitsPositive bitsFit (Nat.pos_of_ne_zero empty)
      multiple extent (Nat.zero_add _) boot _ (prefix_empty _)
    have returnPC : finished.pc = base + 96#64 := by
      rw [result.pc, if_neg notEmpty, scanPC, BitVec.add_assoc]
      rfl
    have finalLive : (runDecoded finish finished).status = .Running :=
      result.live.trans readyRunning
    obtain ⟨_, last⟩ := fragment_replay return_checked returnPC finishedCode finalLive
    rw [invocationCode, if_neg empty, run_append, run_append, run_append]
    exact ⟨_, (guard.append (prepare.append loop)).append last⟩

end Crypto.KzgBitReversal.ARM64
