import Proofs.KzgBitReversal.ARM64ScanTrace

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.KzgCellIndices.ARM64 (observations observations_append)

def invocationTrace (pc sp base link : Word) (bits stride : Nat) : List InstructionObservation :=
  if stride = 0 then
    scalarTrace sp (pc + 88) 1 pc ++ scalarTrace sp link 1 (pc + 88)
  else
    scalarTrace sp (pc + 4) 1 pc ++
      (scalarTrace sp (pc + 16) 3 (pc + 4) ++ scanTrace (pc + 16) sp base bits stride (2 ^ bits) 0) ++
      scalarTrace sp link 1 (pc + 88)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem invocation_observes (bits stride : Nat) (s : Arm64.State)
    (running : s.status = .Running) (bitsPositive : 0 < bits) (bitsFit : bits < 64)
    (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (size : s.readReg64 .x2 = BitVec.ofNat 64 stride)
    (length : s.readReg64 .x1 = BitVec.ofNat 64 (2 ^ bits))
    (allowed : arenaGrants (s.readReg64 .x0) bits stride s.mem) :
    observations (invocationCode bits stride) s =
      invocationTrace s.pc s.sp (s.readReg64 .x0) (s.readReg64 .lr) bits stride := by
  let checked := runDecoded [zeroSize] s
  obtain ⟨guardPC, guardMem, guardRegs, guardLive, guardSP⟩ := skip_effect s
  change checked.regs = s.regs at guardRegs
  change checked.sp = s.sp at guardSP
  have same (r : Arm64.Reg) : checked.readReg64 r = s.readReg64 r := by
    cases r <;> simp [Arm64.State.readReg64, guardRegs, guardSP]
  have checkedLive := guardLive.trans running
  by_cases empty : stride = 0
  · subst stride
    change s.readReg64 .x2 = 0#64 at size
    rw [invocationCode, if_pos rfl, List.append_nil, observations_append, guard_trace s running,
      if_pos size, return_trace checked checkedLive, guardPC, if_pos size, guardSP, same .lr,
      invocationTrace, if_pos rfl]
  · let ready := runDecoded setup checked
    let finished := runDecoded (scanCode bits stride (2 ^ bits) 0) ready
    have nonzero : s.readReg64 .x2 ≠ 0#64 := by
      rw [size]
      intro h
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero,
        Nat.mod_eq_of_lt (stride_bound bits stride bitsPositive extent)] at h'
      exact empty h'
    have checkedPC : checked.pc = s.pc + 4 := by simpa only [if_neg nonzero] using guardPC
    have checkedLength := (same .x1).trans length
    obtain ⟨shift, count, pc, mem, readyLive, readySP, pointer, nReg, sizeReg, readyLink⟩ :=
      setup_effect checked bits bitsPositive bitsFit checkedLength
    have readyRunning := readyLive.trans checkedLive
    have scanPC : ready.pc = s.pc + 16 := by
      rw [pc, checkedPC, BitVec.add_assoc]
      rfl
    have boot : ScanReady bits stride 0 ready := by
      refine ⟨count, sizeReg.trans ((same .x2).trans size), shift, nReg.trans checkedLength, ?_⟩
      rw [pointer, same .x0, mem, guardMem]
      exact allowed
    have notEmpty : 2 ^ bits ≠ 0 := by positivity
    have result := scan_effect (2 ^ bits) 0 ready bitsPositive bitsFit (Nat.pos_of_ne_zero empty)
      multiple extent (Nat.zero_add _) boot _ (prefix_empty _)
    have returnPC : finished.pc = s.pc + 88 := by
      rw [result.pc, if_neg notEmpty, scanPC, BitVec.add_assoc]
      rfl
    have finalLive : finished.status = .Running := result.live.trans readyRunning
    have setupValues := setup_trace checked bits bitsPositive bitsFit checkedLength checkedLive
    have loopValues := scan_observes (2 ^ bits) 0 ready readyRunning bitsPositive bitsFit
      (Nat.pos_of_ne_zero empty) multiple extent (Nat.zero_add _) boot
    rw [invocationCode, if_neg empty, observations_append, observations_append, observations_append,
      Crypto.KzgCellIndices.ARM64.run_append, Crypto.KzgCellIndices.ARM64.run_append,
      guard_trace s running, if_neg nonzero, setupValues, loopValues, return_trace finished finalLive,
      invocationTrace, if_neg empty, result.stack, result.link, returnPC, readySP, guardSP, readyLink, same .lr,
      pointer, same .x0, scanPC, checkedPC, BitVec.add_assoc]
    rfl

end Crypto.KzgBitReversal.ARM64
